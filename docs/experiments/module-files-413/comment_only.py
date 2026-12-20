"""Comment-only edits on main and what Lean `module` files would save on them (#413).

For the last N commits on a ref that modify a `.lean` file under Feijoa/, an edited file is
comment-only when it is unchanged after removing comments and collapsing whitespace. As plain
files, a commit rebuilds its edited files and all their transitive importers. As module files with
every definition exposed, a comment-only file's importers are replayed, so the commit rebuilds its
edited files and the importers of its other edited files only. Files at the top of the DAG stay
ordinary files (`Feijoa/Audit.lean`, `Main.lean`, `FeijoaTests`, `tools`) and are rebuilt in both
cases. Proof-only edits are not detected here, so the saving printed is a lower bound.

Seconds are the per-module times of a `lake build` log of today's tree (pass `-` to skip); a
module that no longer exists counts as 0 s.

Usage: python3 comment_only.py <repo> <ref> <N> <lake-build-log or ->
"""
import collections, re, subprocess, sys

repo, ref, N, log = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
git = lambda *a: subprocess.run(["git", "-C", repo, *a], capture_output=True, text=True,
                                stdin=subprocess.DEVNULL).stdout

times = {}
if log != "-":
    for m in re.finditer(r"Built ([\w.]+) \(([\d.]+)(ms|s|min)\)", open(log).read()):
        v = float(m.group(2))
        times[m.group(1)] = v / 1000 if m.group(3) == "ms" else v * 60 if m.group(3) == "min" else v
secs = lambda mods: sum(times.get(m, 0.0) for m in mods)
mod = lambda files: {f[:-5].replace("/", ".") for f in files}
ordinary = lambda m: m in ("Feijoa.Audit", "Main") or m.startswith(("FeijoaTests", "tools."))


def strip(src):
    """The source without comments, whitespace collapsed; string literals kept."""
    out, i, depth = [], 0, 0
    while i < len(src):
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and src.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            i += 1; continue
        if src.startswith("--", i):
            j = src.find("\n", i); i = len(src) if j < 0 else j; continue
        if src[i] == '"':
            j = i + 1
            while j < len(src) and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(src[i:j + 1]); i = j + 1; continue
        out.append(src[i]); i += 1
    return re.sub(r"\s+", " ", "".join(out)).strip()


def importers(rev, mods):
    """Transitive importers of `mods` among the .lean files at `rev`."""
    rev_imp = collections.defaultdict(set)
    for f in git("ls-tree", "-r", "--name-only", rev).split():
        if f.endswith(".lean"):
            for i in re.findall(r"^(?:public |meta )*import (?:all )?([\w.]+)", git("show", f"{rev}:{f}"), re.M):
                rev_imp[i].add(f[:-5].replace("/", "."))
    seen, stack = set(), list(mods)
    while stack:
        for y in rev_imp[stack.pop()]:
            if y not in seen:
                seen.add(y); stack.append(y)
    return seen


n_edit, total_plain, total_saved = 0, 0.0, 0.0
for c in git("log", "--format=%h", "--no-merges", f"-n{N}", ref).split():
    files = [f for f in git("diff", "--name-only", "--diff-filter=M", f"{c}^", c).split()
             if f.endswith(".lean") and f.startswith("Feijoa/")]
    if not files:
        continue
    n_edit += 1
    plain = importers(c, mod(files)) | mod(files)
    total_plain += secs(plain)
    co = [f for f in files if strip(git("show", f"{c}^:{f}")) == strip(git("show", f"{c}:{f}"))]
    if co:
        code = [f for f in files if f not in co]
        modular = importers(c, mod(code)) | mod(files) | {m for m in plain if ordinary(m)}
        total_saved += secs(plain) - secs(modular)
        print(f"{c}: {len(files)} edited, comment-only {' '.join(co)}; rebuilt as plain files "
              f"{len(plain)} ({secs(plain):.0f} s), as module files {len(modular)} ({secs(modular):.0f} s)")
print(f"{n_edit} commits edit a Feijoa/ .lean file; as plain files they rebuild {total_plain:.0f} s; "
      f"comment-only edits as module files save {total_saved:.0f} s")
