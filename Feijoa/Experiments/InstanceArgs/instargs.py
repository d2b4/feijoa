#!/usr/bin/env python3
"""ADR-19 trial spike (issue #350): restricted instance arguments over lib/Hierarchy.

Usage (from the repository root, after `lake build`):

    python3 Feijoa/Experiments/InstanceArgs/instargs.py OUT

`src/Hierarchy/*.fj` beside this script are lib/Hierarchy files rewritten with instance
arguments. The script copies lib/ to OUT/lib, turns each rewritten file into today's `.fj` by
inserting a named hole `?iaN` at every instance slot, asks `feijoa check --goals --json` for
each hole's goal, fills a hole when the first non-empty candidate tier has exactly one match,
and repeats until no hole is left. It then checks the result, compares its emitted V1 with the
original module's, and counts hierarchy paths, lines and characters before and after.

Nothing here is trusted: the search runs outside Feijoa, and `feijoa check` checks what it
writes. The spike stands in for an elaborator; the design note is docs/design/instance-args.md.

Spike restrictions (not design restrictions):
- an instance binder must come before every explicit binder of its declaration;
- in modules the spike does not rewrite, the first explicit binder of a declaration is read as
  an instance binder when its type is a class, and a `def` whose result is a class and whose
  explicit binders are all class-typed is read as an instance with premises;
- local binders are assumed not to shadow a global with an instance slot or a class field.
"""
import json
import pathlib
import re
import shutil
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LIB = ROOT / "lib"
FEIJOA = ROOT / ".lake" / "build" / "bin" / "feijoa"
SRC = HERE / "src"
CTL = ROOT / "tools" / "feijoa-lsp-ctl.py"
REWRITTEN = ["Hierarchy.Ring", "Hierarchy.OrderedRing", "Hierarchy.OrderedField"]
# Rocq code lines at Quince b351c18 (docs/experiments/m12-2-algebra-tower.md, table 1).
ROCQ_LINES = {"Hierarchy.Ring": 176, "Hierarchy.OrderedRing": 165, "Hierarchy.OrderedField": 96}
MAX_ROUNDS = 12

# ---------------------------------------------------------------------------------------------
# Tokens
# ---------------------------------------------------------------------------------------------

TOKEN_RE = re.compile(
    r"(?P<comment>--[^\n]*)|(?P<ws>\s+)|(?P<lvl>\.\{[^}]*\})|(?P<open2>\{\{)|(?P<close2>\}\})"
    r"|(?P<hole>\?[A-Za-z_][A-Za-z0-9_']*)|(?P<id>[A-Za-z_][A-Za-z0-9_']*)|(?P<num>[0-9]+)"
    r"|(?P<arrow>->|=>|:=)|(?P<p>.)", re.S)


def tokenize(text):
    toks = []
    for m in TOKEN_RE.finditer(text):
        toks.append((m.lastgroup, m.group()))
    return toks


def significant(toks):
    return [(i, k, t) for i, (k, t) in enumerate(toks) if k not in ("ws", "comment")]


# ---------------------------------------------------------------------------------------------
# Type trees: an atom is a str, a meta is ('?', n), an application is (head, (args...)).
# ---------------------------------------------------------------------------------------------

def parse_tree(text):
    toks = [t for k, t in tokenize(text) if k not in ("ws", "comment")]
    # join identifier + level suffix and qualified names A.B.C into one atom
    merged = []
    for t in toks:
        if t.startswith(".{") and merged:
            continue  # drop level arguments
        merged.append(t)
    pos = 0

    def atom():
        nonlocal pos
        t = merged[pos]
        if t == "(":
            pos += 1
            e = app()
            assert merged[pos] == ")", (text, merged[pos:])
            pos += 1
            return e
        pos += 1
        if t.startswith("?"):
            return ("?", t)
        # qualified name: strip module prefix (Hierarchy.Ring.IsRing -> IsRing)
        while pos + 1 < len(merged) and merged[pos] == "." and re.match(r"[A-Za-z_]", merged[pos + 1]):
            t = merged[pos + 1]
            pos += 2
        return t

    def app():
        nonlocal pos
        items = []
        while pos < len(merged) and merged[pos] not in (")",) and merged[pos] not in ("->", ":=", ";"):
            items.append(atom())
        if not items:
            raise ValueError("empty application in " + text)
        head, args = items[0], items[1:]
        if isinstance(head, tuple) and head[0] != "?":
            return (head[0], tuple(head[1]) + tuple(args)) if args else head
        return (head, tuple(args)) if args else head

    tree = app()
    return tree


def head_args(tree):
    if isinstance(tree, tuple) and tree[0] != "?":
        return tree[0], list(tree[1])
    return tree, []


def strip_el(tree):
    h, a = head_args(tree)
    if h == "El" and len(a) == 1:
        return strip_el(a[0])
    return tree


def subst(tree, env):
    if isinstance(tree, str):
        return env.get(tree, tree)
    if tree[0] == "?":
        return tree
    h = env.get(tree[0], tree[0])
    args = tuple(subst(a, env) for a in tree[1])
    hh, ha = head_args(h) if not isinstance(h, str) else (h, [])
    return (hh, tuple(ha) + args)


def show(tree):
    if isinstance(tree, str):
        return tree
    if tree[0] == "?":
        return tree[1]
    return "(" + " ".join([tree[0]] + [show(a) for a in tree[1]]) + ")"


def match(pat, ground, binding):
    """Match a goal tree (metas are pattern variables) against a candidate tree."""
    if isinstance(pat, tuple) and pat[0] == "?":
        if pat in binding:
            return binding[pat] == ground
        binding[pat] = ground
        return True
    if isinstance(pat, str) or isinstance(ground, str):
        return pat == ground
    if pat[0] != ground[0] or len(pat[1]) != len(ground[1]):
        return False
    return all(match(p, g, binding) for p, g in zip(pat[1], ground[1]))


def pmatch(pat, ground, pvars, binding):
    """Match a declared instance's premise (pattern variables `pvars`) against a candidate."""
    if isinstance(pat, str) and pat in pvars:
        if pat in binding:
            return binding[pat] == ground
        binding[pat] = ground
        return True
    if isinstance(pat, str) or isinstance(ground, str):
        return pat == ground
    if isinstance(pat, tuple) and pat[0] == "?":
        return False
    hp, ap = head_args(pat)
    hg, ag = head_args(ground)
    if hp in pvars:
        return False
    return hp == hg and len(ap) == len(ag) and all(pmatch(p, g, pvars, binding) for p, g in zip(ap, ag))


# ---------------------------------------------------------------------------------------------
# Declarations: classes (structures), signatures with instance slots, declared instances
# ---------------------------------------------------------------------------------------------

def split_binders(sig):
    """sig: list of significant tokens after the declared name; returns (binders, rest)."""
    binders = []
    i = 0
    pairs = {"(": ")", "{": "}", "[": "]"}
    while i < len(sig) and sig[i][2] in pairs:
        opener = sig[i][2]
        depth = 0
        j = i
        while True:
            t = sig[j][2]
            if t in ("(", "{", "["):
                depth += 1
            elif t in (")", "}", "]"):
                depth -= 1
                if depth == 0:
                    break
            j += 1
        inner = [t for _, _, t in sig[i + 1:j]]
        colon = inner.index(":")
        names = inner[:colon]
        typ = " ".join(inner[colon + 1:])
        mode = {"(": "explicit", "{": "implicit", "[": "instance"}[opener]
        binders.append((mode, names, typ))
        i = j + 1
    return binders, sig[i:]


class Module:
    def __init__(self, name, text, rewritten):
        self.name = name
        self.text = text
        self.rewritten = rewritten


slot_params = {}  # declaration -> the name of its instance parameter


def scan_module(mod, classes, slots, instances, fields):
    """Collect classes, declarations with an instance slot, and declared instances."""
    toks = tokenize(mod.text)
    sig = significant(toks)
    n = len(sig)
    section_vars = []  # list of (mode, name, type)
    section_stack = []
    includes = set()
    i = 0
    while i < n:
        _, k, t = sig[i]
        if t == "section":
            section_stack.append((sig[i + 1][2], list(section_vars), set(includes)))
            i += 2
            continue
        if t == "variable":
            j = i + 1
            bs, rest = split_binders(sig[j:])
            for mode, names, typ in bs:
                for nm in names:
                    section_vars.append((mode, nm, typ))
            i = j + len(sig[j:]) - len(rest)
            continue
        if t == "include":
            j = i + 1
            while j < n and sig[j][1] == "id" and sig[j][2] not in (
                    "theorem", "def", "opaque", "axiom", "instance", "structure", "end", "section", "variable"):
                includes.add(sig[j][2])
                j += 1
            i = j
            continue
        if t == "end" and i + 1 < n and section_stack and sig[i + 1][2] == section_stack[-1][0]:
            _, section_vars, includes = section_stack.pop()
            i += 2
            continue
        if t == "structure":
            name = sig[i + 1][2]
            j = i + 2
            if sig[j][1] == "lvl":
                j += 1
            bs, rest = split_binders(sig[j:])
            j += len(sig[j:]) - len(rest)
            nimp = 0
            params = []
            for mode, names, typ in bs:
                for nm in names:
                    if mode == "implicit" and not params:
                        nimp += 1
                    else:
                        params.append(nm)
            # skip ': U ...' up to 'extends' or 'where'
            while sig[j][2] not in ("extends", "where"):
                j += 1
            subs = []
            if sig[j][2] == "extends":
                k0 = j + 1
                while sig[j][2] != "where":
                    j += 1
                ptext = mod.text_of(sig, k0, j)
                ptree = parse_tree(ptext)
                subs.append(("to" + head_args(ptree)[0], ptree))
            j += 1  # after where
            flist = []
            while sig[j][2] != "end":
                fname = sig[j][2]
                k0 = j + 2
                depth = 0
                while not (depth == 0 and sig[j][2] in (";", "end")):
                    if sig[j][2] in ("(", "{", "["):
                        depth += 1
                    elif sig[j][2] in (")", "}", "]"):
                        depth -= 1
                    j += 1
                ftext = mod.text_of(sig, k0, j)
                flist.append((fname, ftext))
                if sig[j][2] == ";":
                    j += 1
            classes[name] = {"nimp": nimp, "params": params, "subs": subs, "fields": flist,
                             "module": mod.name}
            for fname, ftext in flist:
                fields.setdefault(fname, []).append(name)
            i = j + 1
            continue
        if t in ("theorem", "def", "opaque") or (t == "instance" and sig[i + 1][2] in ("theorem", "def")):
            is_inst = t == "instance"
            if is_inst:
                i += 1
            name = sig[i + 1][2]
            j = i + 2
            if j < n and sig[j][1] == "lvl":
                j += 1
            bs, rest = split_binders(sig[j:])
            j += len(sig[j:]) - len(rest)
            # result type: up to ':='
            assert sig[j][2] == ":", (mod.name, name, sig[j])
            k0 = j + 1
            depth = 0
            while not (depth == 0 and sig[j][2] == ":="):
                if sig[j][2] in ("(", "{", "["):
                    depth += 1
                elif sig[j][2] in (")", "}", "]"):
                    depth -= 1
                j += 1
            rtext = mod.text_of(sig, k0, j)
            own_text = mod.text_of(sig, i + 2, j)
            mentioned = set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", own_text)) | includes
            # transitive closure under section variable types
            used = []
            changed = True
            while changed:
                changed = False
                for mode, nm, typ in section_vars:
                    if nm in mentioned and nm not in used:
                        used.append(nm)
                        mentioned |= set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", typ))
                        changed = True
            eff = [(mode, nm, typ) for mode, nm, typ in section_vars if nm in used]
            for mode, names, typ in bs:
                for nm in names:
                    eff.append((mode, nm, typ))
            first_exp = next(((mode, nm, typ) for mode, nm, typ in eff if mode != "implicit"), None)
            if first_exp is not None:
                fmode, fname_, ftyp = first_exp
                fhead = head_args(parse_tree(ftyp))[0]
                if fmode == "instance" or (not mod.rewritten and fhead in classes):
                    slots[name] = fhead
                    slot_params[name] = fname_
            # declared instances
            rtree = None
            try:
                rtree = parse_tree(rtext)
            except Exception:
                pass
            rhead = head_args(rtree)[0] if rtree is not None else None
            if rhead in classes:
                explicit = [(mode, nm, typ) for mode, nm, typ in eff if mode != "implicit"]
                prem = [(nm, parse_tree(typ)) for mode, nm, typ in explicit]
                all_class = all(head_args(p)[0] in classes for _, p in prem)
                if is_inst or (not mod.rewritten and all_class and t == "def" and prem):
                    pvars = {nm for mode, nm, typ in eff if mode == "implicit"}
                    instances.append({"name": name, "premises": [p for _, p in prem],
                                      "result": rtree, "pvars": pvars, "module": mod.name})
            i = j + 1
            continue
        i += 1


def module_text_of(self, sig, a, b):
    toks = self._toks
    lo = sig[a][0]
    hi = sig[b][0] if b < len(sig) else len(toks)
    return "".join(t for k, t in toks[lo:hi] if k != "comment")


Module.text_of = module_text_of


def load_module(path, name, rewritten):
    text = path.read_text()
    m = Module(name, text, rewritten)
    m._toks = tokenize(text)
    return m


# ---------------------------------------------------------------------------------------------
# Rewriting instance syntax to today's .fj with named holes
# ---------------------------------------------------------------------------------------------

def desugar(text, slots, fields, classes, counter):
    """Return (text with ?iaN holes, {hole: kind}) for a spike source."""
    toks = tokenize(text)
    out = []
    holes = {}
    i = 0
    n = len(toks)
    in_struct = False
    bracket_stack = []

    def next_sig(j):
        while j < n and toks[j][0] in ("ws", "comment"):
            j += 1
        return j

    def prev_sig(j):
        j -= 1
        while j >= 0 and toks[j][0] in ("ws", "comment"):
            j -= 1
        return j

    current = None
    while i < n:
        k, t = toks[i]
        if k == "id" and t in ("theorem", "def", "opaque"):
            current = toks[next_sig(i + 1)][1]
        if k == "id" and t == "structure":
            in_struct = True
        if in_struct:
            out.append(t)
            if k == "id" and t == "end":
                in_struct = False
            i += 1
            continue
        if k == "id" and t == "instance" and toks[next_sig(i + 1)][1] in ("def", "theorem"):
            i = next_sig(i + 1)
            continue
        if k == "p" and t == "[":
            j = next_sig(i + 1)
            jj = next_sig(j + 1)
            if toks[j][0] == "id" and toks[jj][1] == ":":
                bracket_stack.append("inst")
                out.append("(")
                i += 1
                continue
            bracket_stack.append("other")
        if k == "p" and t == "]" and bracket_stack:
            kind = bracket_stack.pop()
            out.append(")" if kind == "inst" else "]")
            i += 1
            continue
        if k == "id":
            p = prev_sig(i)
            prev = toks[p][1] if p >= 0 else ""
            if prev in (".", "@", "theorem", "def", "opaque", "instance") or toks[i - 1][1] == ".":
                out.append(t)
                i += 1
                continue
            j = next_sig(i + 1)
            if j < n and toks[j][1] == ":" and prev in ("(", "{", "["):
                out.append(t)
                i += 1
                continue
            is_slot = t in slots
            is_method = (not is_slot) and t in fields and len(fields[t]) == 1
            if is_slot or is_method:
                head = t if is_slot else f"{fields[t][0]}_{t}"
                # The inserted argument is wrapped with its head, `(f ?iaN)`, so that a method
                # written as a bare argument (`g x m y`) stays one argument (`g x (m ?iaN) y`).
                out.append("(" + head)
                i += 1
                if i < n and toks[i][0] == "lvl":
                    out.append(toks[i][1])
                    i += 1
                j = next_sig(i)
                if j < n and toks[j][0] == "open2":
                    # explicit instance {{e}}
                    depth = 1
                    m = j + 1
                    while depth:
                        if toks[m][0] == "open2":
                            depth += 1
                        elif toks[m][0] == "close2":
                            depth -= 1
                        m += 1
                    inner = "".join(tt for _, tt in toks[j + 1:m - 1])
                    out.append(" (" + inner.strip() + "))")
                    i = m
                    continue
                if is_slot and t == current:
                    # A structurally recursive self-call passes its fixed parameters unchanged,
                    # so its instance slot is the declaration's own instance parameter.
                    out.append(" " + slot_params[t] + ")")
                    continue
                counter[0] += 1
                h = f"?ia{counter[0]}"
                holes[h[1:]] = head
                out.append(" " + h + ")")
                continue
        out.append(t)
        i += 1
    return "".join(out), holes


# ---------------------------------------------------------------------------------------------
# Candidate search
# ---------------------------------------------------------------------------------------------

def class_type(tree, classes):
    tree = strip_el(tree)
    h, a = head_args(tree)
    if h in classes:
        return (h, tuple(a[classes[h]["nimp"]:]))
    return None


def closure(base, classes, max_depth=8):
    """base: list of (expr, depth, (cls, args)). Adds parent projections and class fields."""
    out = []
    seen = set()
    todo = list(base)
    while todo:
        expr, depth, (cls, args) = todo.pop(0)
        if (expr) in seen:
            continue
        seen.add(expr)
        out.append((expr, depth, (cls, args)))
        if depth >= max_depth:
            continue
        info = classes[cls]
        env = dict(zip(info["params"], args))
        subs = list(info["subs"])
        for fname, ftext in info["fields"]:
            try:
                ft = parse_tree(ftext)
            except Exception:
                continue
            if head_args(ft)[0] in classes:
                subs.append((fname, ft))
        for fname, ft in subs:
            st = subst(ft, env)
            h, a = head_args(st)
            # a field or parent type is written without the carrier, so `a` holds the class's
            # explicit parameters only
            todo.append((f"{expr}.{fname}", depth + 1, (h, tuple(a))))
    return out


def candidates(goal, classes, instances):
    """Return candidate tiers for a goal's locals: T1 locals + projections, T2/T3 instances."""
    base = []
    for loc in goal["locals"]:
        try:
            tree = parse_tree(loc["type"])
        except Exception:
            continue
        ct = class_type(tree, classes)
        if ct is not None:
            base.append((loc["name"], 0, ct))
    t1 = closure(base, classes)
    t2base, t3base = [], []
    for inst in instances:
        rh, ra = head_args(inst["result"])
        if not inst["premises"]:
            t2base.append((inst["name"], 1, (rh, tuple(ra))))
            continue
        # assign each premise from T1 (one instance application deep)
        assigns = [({}, [])]
        for prem in inst["premises"]:
            ph, pa = head_args(prem)
            nxt = []
            for binding, exprs in assigns:
                for expr, d, (ch, ca) in t1:
                    if ch != ph or len(ca) != len(pa):
                        continue
                    b = dict(binding)
                    if all(pmatch(p, g, inst["pvars"], b) for p, g in zip(pa, ca)):
                        nxt.append((b, exprs + [expr]))
            assigns = nxt
        depth_of = {e: d for e, d, _ in t1}
        rvars = set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", show(inst["result"]))) & inst["pvars"]
        for binding, exprs in assigns:
            if not rvars <= set(binding):
                continue  # a result index no premise determines
            res = subst(inst["result"], binding)
            h, a = head_args(res)
            expr = inst["name"] + " " + " ".join(e if "." not in e and " " not in e else f"({e})" for e in exprs)
            t3base.append((expr, 1 + max(depth_of[e] for e in exprs), (h, tuple(a))))
    return [t1, closure(t2base, classes), closure(t3base, classes)]


def resolve_goal(goal, classes, instances, overlap, convert=None):
    """Pick a candidate for one hole. Candidates match the goal syntactically, with the goal's
    metavariables as pattern variables. `convert(expr)`, when given, is asked instead for the
    candidates of the goal's class when none matches syntactically: it reports whether the
    checker accepts the declaration with that candidate in the hole, which stands in for the
    elaborator's unification up to conversion (a goal index may be an unreduced term such as
    `of_nat plus z o 0` where the candidate has `z`)."""
    target = class_type(parse_tree(goal["target"]), classes)
    if target is None:
        return ("error", f"target is not a class: {goal['target']}", [])
    tcls, targs = target
    tiers = candidates(goal, classes, instances)
    for use_convert in ((False, True) if convert else (False,)):
        for tier_no, tier in enumerate(tiers, start=1):
            found = []
            for expr, depth, (cls, args) in tier:
                if cls != tcls or len(args) != len(targs):
                    continue
                b = {}
                if (convert(expr) if use_convert else all(match(p, g, b) for p, g in zip(targs, args))):
                    found.append((expr, depth, (cls, args)))
            if found:
                return decide(found, tier_no, overlap, use_convert)
    return ("none", None, [], 0)


def decide(found, tier_no, overlap, converted):
    """One match is taken. Several matches of one type are a diamond, taken by the shortest
    path only in overlap mode. Several matches of different types are ambiguous."""
    tag = "+conv" if converted else ""
    if len(found) == 1:
        return ("ok" + tag, found[0][0], found, tier_no)
    if len({f[2] for f in found}) == 1:
        if overlap:
            best = min(found, key=lambda f: (f[1], len(f[0])))
            return ("overlap" + tag, best[0], found, tier_no)
        return ("diamond" + tag, None, found, tier_no)
    return ("ambiguous" + tag, None, found, tier_no)


# ---------------------------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------------------------

def run(cmd, timeout=600):
    return subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)


def goals_of(path, root):
    """Open goals of a file, from the warm LSP daemon (tools/feijoa-lsp-ctl.py).

    `feijoa check --goals` is not used: on main at 5be7bd1 its goal pass rejects
    lib/Foundations/Naturals.fj (`sub`, NON_STRUCTURAL_RECURSION), which batch `feijoa check`
    and the LSP accept, so it cannot inspect a module that imports Foundations.Naturals."""
    r = run([sys.executable, str(CTL), "--root", str(root), "goals", "--json", str(path)])
    try:
        return json.loads(r.stdout)
    except json.JSONDecodeError:
        raise SystemExit(f"{path}: no JSON from feijoa-lsp-ctl:\n{r.stdout}\n{r.stderr}")


def accepts(text, hole, expr, goal, path, root):
    """Does the checker accept `goal`'s declaration with `expr` in `hole` (other holes open)?"""
    cand = text.replace(f"?{hole}", f"({expr})", 1)
    r = subprocess.run([sys.executable, str(CTL), "--root", str(root), "try", "--stdin", "--json", str(path)],
                       input=cand, capture_output=True, text=True, timeout=600)
    d = json.loads(r.stdout)
    line = goal["span"]["line"]
    return not any(x["severity"] == "error" and x["code"] != "UNSOLVED_HOLE" and x["line"] == line
                   for x in d.get("diagnostics", []))


def stop_daemon(root):
    run([sys.executable, str(CTL), "--root", str(root), "stop"])


def mod_path(root, modname):
    return root / (modname.replace(".", "/") + ".fj")


def resolve_module(modname, src_text, out_lib, slots, fields, classes, instances, overlap, log):
    counter = [0]
    text, holes = desugar(src_text, slots, fields, classes, counter)
    target = mod_path(out_lib, modname)
    stats = {"holes": len(holes), "tier": {1: 0, 2: 0, 3: 0}, "overlap": 0, "converted": 0,
             "rounds": 0, "unresolved": []}
    pending = dict(holes)
    for rnd in range(1, MAX_ROUNDS + 1):
        target.write_text(text)
        if not pending:
            break
        stats["rounds"] = rnd
        d = goals_of(target, out_lib)
        if d.get("status") != "goals":
            stop_daemon(out_lib)
            raise SystemExit(f"{modname}: round {rnd}: expected goals, got:\n{json.dumps(d)[:3000]}")
        progress = 0
        seen = set()
        for g in d["goals"]:
            h = g["hole"]
            if h not in pending or h in seen:
                continue
            seen.add(h)
            res = resolve_goal(g, classes, instances, overlap,
                               convert=lambda e, h=h, g=g: accepts(text, h, e, g, target, out_lib))
            kind = res[0]
            if kind.endswith("+conv"):
                stats["converted"] += kind.startswith(("ok", "overlap"))
                kind = kind[:-5]
            if kind in ("ok", "overlap"):
                fill = res[1]
                text = text.replace(f"?{h}", f"({fill})" if " " in fill or "." in fill else fill, 1)
                stats["tier"][res[3]] += 1
                if kind == "overlap":
                    stats["overlap"] += 1
                    log.append(f"  {modname} {h} ({g['declaration'].split('.')[-1]}): overlap among "
                               f"{len(res[2])} candidates of type {show_ct(res[2][0][2])}; took {fill}")
                del pending[h]
                progress += 1
        missing = [h for h in pending if h not in seen]
        if missing:
            raise SystemExit(f"{modname}: holes not reported by feijoa: {missing}")
        if progress == 0:
            for g in d["goals"]:
                h = g["hole"]
                if h in pending:
                    res = resolve_goal(g, classes, instances, overlap,
                                       convert=lambda e, h=h, g=g: accepts(text, h, e, g, target, out_lib))
                    stats["unresolved"].append((h, g["declaration"], g["target"], res[0],
                                                [f[0] for f in res[2]]))
            break
    stats["text"] = text
    return stats


def show_ct(ct):
    cls, args = ct
    return " ".join([cls] + [show(a) for a in args])


def code_lines(text):
    return [ln for ln in text.splitlines() if ln.strip() and not ln.strip().startswith("--")]


def count_paths(text, slots, fields, spike):
    """Lemma applications at an instance slot, and how many pass a hand-written path; class
    field accesses, and how many cross at least one intermediate structure (k >= 2 hops)."""
    toks = [(k, t) for k, t in tokenize(text) if k not in ("comment",)]
    sigt = [(k, t) for k, t in toks if k != "ws"]
    apps = app_paths = 0
    projs = proj_paths = 0
    in_struct = False
    i = 0
    n = len(sigt)
    while i < n:
        k, t = sigt[i]
        if t == "structure":
            in_struct = True
        if in_struct:
            if t == "end":
                in_struct = False
            i += 1
            continue
        prev = sigt[i - 1][1] if i else ""
        if k == "id" and t in slots and prev not in (".", "@", "theorem", "def", "opaque", "instance"):
            j = i + 1
            if j < n and sigt[j][0] == "lvl":
                j += 1
            if j < n and sigt[j][1] == ":":  # a binder named like the global
                i += 1
                continue
            apps += 1
            if spike and not (j < n and sigt[j][0] == "open2"):
                i = j
                continue
            # the instance argument: an atom, possibly a dot chain or a parenthesized term
            if spike:
                j += 1
            arg = []
            if sigt[j][1] == "(":
                depth = 0
                while True:
                    arg.append(sigt[j][1])
                    if sigt[j][1] == "(":
                        depth += 1
                    elif sigt[j][1] == ")":
                        depth -= 1
                        if depth == 0:
                            break
                    j += 1
            else:
                arg.append(sigt[j][1])
                while j + 2 < n and sigt[j + 1][1] == "." and sigt[j + 2][0] == "id":
                    arg += [".", sigt[j + 2][1]]
                    j += 2
            if len(arg) > 1:
                app_paths += 1
            i = j + 1
            continue
        if spike and k == "id" and t in fields and t not in slots and prev not in (".", "@") \
                and not (i + 1 < n and sigt[i + 1][1] == ":"):
            projs += 1  # a method call: no path written
            i += 1
            continue
        if k == "id" and prev != "." and i + 2 < n and sigt[i + 1][1] == "." and sigt[i + 2][0] == "id":
            chain = []
            j = i
            while j + 2 < n and sigt[j + 1][1] == "." and sigt[j + 2][0] == "id":
                chain.append(sigt[j + 2][1])
                j += 2
            if chain[-1] in fields:
                projs += 1
                if len(chain) >= 2:
                    proj_paths += 1
            i = j + 1
            continue
        i += 1
    return apps, app_paths, projs, proj_paths


def all_paths(text, classes, fields):
    """Every hand-written hierarchy path: a dot chain `X.f1...fk` (outside `structure` blocks)
    that crosses a structure, that is, k >= 2, or k = 1 and `f1` is a parent projection or a
    class-typed field (the chain's value is a structure)."""
    structural = set()
    for info in classes.values():
        for nm, _ in info["subs"]:
            structural.add(nm)
        for fname, ftext in info["fields"]:
            try:
                if head_args(parse_tree(ftext))[0] in classes:
                    structural.add(fname)
            except Exception:
                pass
    sigt = [(k, t) for k, t in tokenize(text) if k not in ("ws", "comment")]
    n = len(sigt)
    count = 0
    in_struct = False
    i = 0
    while i < n:
        k, t = sigt[i]
        if t == "structure":
            in_struct = True
        if in_struct:
            in_struct = t != "end"
            i += 1
            continue
        prev = sigt[i - 1][1] if i else ""
        if k == "id" and prev != "." and i + 2 < n and sigt[i + 1][1] == "." and sigt[i + 2][0] == "id":
            chain = []
            j = i
            while j + 2 < n and sigt[j + 1][1] == "." and sigt[j + 2][0] == "id":
                chain.append(sigt[j + 2][1])
                j += 2
            if len(chain) >= 2 or chain[0] in structural:
                count += 1
            i = j + 1
            continue
        i += 1
    return count


def emitted_decls(path, root):
    r = run([str(FEIJOA), "check", "--root", str(root), "--emit-v1", str(path)])
    if r.returncode != 0:
        raise SystemExit(f"emit-v1 failed for {path}:\n{r.stdout}\n{r.stderr}")
    decls = {}
    cur = None
    for ln in r.stdout.splitlines():
        m = re.match(r"(theorem|def|opaque|axiom) ([^ .]+(?:\.[^ .{]+)*)", ln)
        if m and not ln.startswith(" "):
            cur = m.group(2)
            decls[cur] = [ln]
        elif cur is not None:
            decls[cur].append(ln)
    return {k: ("\n".join(v)) for k, v in decls.items()}


def assumption_summary(d):
    decls = d.get("declarations", [])
    withA = [x["name"] for x in decls if x.get("assumptions")]
    return f"{len(decls)} declarations, {len(withA)} with assumptions" + (f" {withA[:5]}" if withA else "")


def check_time(path, root, runs=3):
    best = None
    out = None
    for _ in range(runs):
        t0 = time.perf_counter()
        r = run([str(FEIJOA), "check", "--root", str(root), str(path)])
        dt = time.perf_counter() - t0
        out = r
        best = dt if best is None else min(best, dt)
    return best, out


def main():
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    out = pathlib.Path(sys.argv[1]).resolve()
    if not FEIJOA.exists():
        raise SystemExit("run `lake build` first")
    out_lib = out / "lib"
    if out_lib.exists():
        shutil.rmtree(out_lib)
    shutil.copytree(LIB, out_lib)

    classes, slots, instances, fields = {}, {}, [], {}
    order = ["Operations", "Orders", "Apartness", "Monoid", "Group", "Ring", "ApartRing", "Field",
             "OrderedRing", "OrderedField"]
    srcs = {}
    for stem in order:
        modname = f"Hierarchy.{stem}"
        spike_path = SRC / "Hierarchy" / f"{stem}.fj"
        rew = modname in REWRITTEN
        path = spike_path if rew else LIB / "Hierarchy" / f"{stem}.fj"
        m = load_module(path, modname, rew)
        scan_module(m, classes, slots, instances, fields)
        if rew:
            srcs[modname] = m.text
    clashes = {f: c for f, c in fields.items() if len(c) > 1}
    print(f"classes: {len(classes)}  globals with an instance slot: {len(slots)}  "
          f"declared instances: {len(instances)}  class fields: {len(fields)} "
          f"(names declared by two classes, not methods: {sorted(clashes) or 'none'})")

    results = {}
    for overlap in (False, True):
        mode = "overlap" if overlap else "strict"
        log = []
        shutil.rmtree(out_lib)
        shutil.copytree(LIB, out_lib)
        for modname in REWRITTEN:
            st = resolve_module(modname, srcs[modname], out_lib, slots, fields, classes, instances,
                                overlap, log)
            results[(mode, modname)] = st
            if st["unresolved"]:
                if overlap:
                    for u in st["unresolved"]:
                        print("UNRESOLVED", modname, u)
                    raise SystemExit(f"{modname}: {len(st['unresolved'])} holes left in overlap mode")
                break  # strict mode stops at the first module with a diamond
        stop_daemon(out_lib)
        if overlap:
            print("\nOverlap picks (all candidates have one type, the class is a proposition):")
            print("\n".join(log) if log else "  none")

    print("\nResolution (strict: one candidate per goal; overlap: equal-type candidates allowed)")
    print(f"{'module':24} {'slots':>5} {'tier1':>5} {'tier3':>5} {'by conv':>7} {'rounds':>6}"
          f" {'strict: unresolved':>19} {'overlap picks':>13}")
    for modname in REWRITTEN:
        ov = results[("overlap", modname)]
        stv = results.get(("strict", modname))
        strict_unres = "not run" if stv is None else str(len(stv["unresolved"]))
        print(f"{modname:24} {ov['holes']:>5} {ov['tier'][1]:>5} {ov['tier'][3]:>5} {ov['converted']:>7} {ov['rounds']:>6}"
              f" {strict_unres:>19} {ov['overlap']:>13}")
        if stv is not None:
            for h, decl, tgt, kind, cands in stv["unresolved"]:
                print(f"    strict {h} in {decl.split('.')[-1]}: {kind} over {len(cands)} candidates")

    print("\nChecking the resolved modules and every module of lib/ that imports them")
    for modname in REWRITTEN:
        p = mod_path(out_lib, modname)
        r = run([str(FEIJOA), "check", "--root", str(out_lib), "--json", str(p)])
        d = json.loads(r.stdout)
        print(f"  {modname}: {d.get('status')}, {assumption_summary(d)}")
        if d.get("status") != "ok":
            print(r.stdout[:3000])
            return 1
    r = run([str(FEIJOA), "check", "--root", str(out_lib), "--json", str(out_lib / "Lib.fj")], timeout=1200)
    d = json.loads(r.stdout)
    print(f"  Lib (all of lib/ over the resolved modules): {d.get('status')}, {assumption_summary(d)}")
    if d.get("status") != "ok":
        print(r.stdout[:3000])
        return 1

    print("\nEmitted V1, resolved against original (statements and bodies)")
    for modname in REWRITTEN:
        a = emitted_decls(mod_path(LIB, modname), LIB)
        b = emitted_decls(mod_path(out_lib, modname), out_lib)
        same_names = sorted(a) == sorted(b)
        stmt_same = sum(1 for k in a if k in b and a[k].split(":=")[0] == b[k].split(":=")[0])
        body_same = sum(1 for k in a if k in b and a[k] == b[k])
        print(f"  {modname}: {len(a)} decls, same names {same_names}, same statement {stmt_same}/{len(a)},"
              f" same body {body_same}/{len(a)}")
        for k in a:
            if k in b and a[k].split(":=")[0] != b[k].split(":=")[0]:
                print(f"    statement differs: {k}")

    print("\nMeasurements (code lines exclude blank and comment lines)")
    print(f"{'module':24} {'Rocq':>5} {'lines before':>12} {'after':>6} {'ratio b/a':>12} {'chars b':>8}"
          f" {'chars a':>8} {'lemma-app paths b':>18} {'after':>10} {'field paths b':>14} {'after':>10}")
    tot = [0] * 12
    for modname in REWRITTEN:
        orig = mod_path(LIB, modname).read_text()
        spk = srcs[modname]
        lb, la = len(code_lines(orig)), len(code_lines(spk))
        cb = sum(len(" ".join(x.split())) for x in code_lines(orig))
        ca = sum(len(" ".join(x.split())) for x in code_lines(spk))
        ab, apb, pb, ppb = count_paths(orig, slots, fields, spike=False)
        aa, apa, pa, ppa = count_paths(spk, slots, fields, spike=True)
        rq = ROCQ_LINES[modname]
        print(f"{modname:24} {rq:>5} {lb:>12} {la:>6} {lb / rq:>5.2f}/{la / rq:<5.2f} {cb:>8} {ca:>8}"
              f" {apb:>8}/{ab:<3} {apb / max(ab, 1):5.1%} {apa:>3}/{aa:<3} {apa / max(aa, 1):4.1%}"
              f" {ppb:>4}/{pb:<3} {ppb / max(pb, 1):5.1%} {ppa:>3}/{pa:<3}")
        for idx, v in enumerate([rq, lb, la, cb, ca, ab, apb, aa, apa, pb, ppb, pa]):
            tot[idx] += v
    ppa_tot = 0
    for modname in REWRITTEN:
        ppa_tot += count_paths(srcs[modname], slots, fields, spike=True)[3]
    rq, lb, la, cb, ca, ab, apb, aa, apa, pb, ppb, pa = tot
    print(f"{'total':24} {rq:>5} {lb:>12} {la:>6} {lb / rq:>5.2f}/{la / rq:<5.2f} {cb:>8} {ca:>8}"
          f" {apb:>8}/{ab:<3} {apb / max(ab, 1):5.1%} {apa:>3}/{aa:<3} {apa / max(aa, 1):4.1%}"
          f" {ppb:>4}/{pb:<3} {ppb / max(pb, 1):5.1%} {ppa_tot:>3}/{pa:<3}")

    print("\nAll hand-written hierarchy paths (dot chains that cross a structure), before / after")
    tb = ta = 0
    for modname in REWRITTEN:
        b = all_paths(mod_path(LIB, modname).read_text(), classes, fields)
        a = all_paths(srcs[modname], classes, fields)
        tb, ta = tb + b, ta + a
        print(f"  {modname}: {b} / {a}")
    print(f"  total: {tb} / {ta}")

    print("\nCheck time, best of 3 (s): original module / resolved module")
    for modname in REWRITTEN:
        tb, _ = check_time(mod_path(LIB, modname), LIB)
        ta, _ = check_time(mod_path(out_lib, modname), out_lib)
        print(f"  {modname}: {tb:.3f} / {ta:.3f}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
