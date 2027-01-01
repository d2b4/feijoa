#!/usr/bin/env python3
"""Compare the checkers of examples/checkers with checkers in Python, on reasons that are right, damaged and false.

    python3 tests/checkers.py .bazel/bin/bin/feijoa      from the repository root, in about 25 seconds

CaDiCaL, which comes with Lean, answers the questions about formulas. The Python checkers are written from the
description of the formats, without looking at the Feijoa ones. A theorem says that a false answer never passes. This
shows that real reasons do, and that a wrong one is refused at the right place.
"""
import heapq
import itertools
import json
import pathlib
import random
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "examples" / "checkers"))
import sat

RUNS = "examples/checkers/Runs.fj"
ROOTS = ["--root", "lib", "--root", "examples/checkers"]
YES, NO = {"inr": True}, {"inr": False}


def feijoa(binary, entry, args, *flags):
    r = subprocess.run([binary, "extract", *ROOTS, RUNS, "--entry", f"CheckerExamples.Runs.{entry}", *flags, "--run", "-"],
                       input=json.dumps(args), capture_output=True, text=True, timeout=120)
    assert r.returncode == 0, (entry, r.returncode, r.stderr[:500])
    return json.loads(r.stdout)


# Formulas

def holds(formula, values):
    return [any(values.get(v, False) == b for b, v in c) for c in formula]


def expected(formula, answer):
    """What the checker should say about the answer of a solver."""
    if "inl" in answer:
        true = holds(formula, {v: b for b, v in answer["inl"]})
        return YES if all(true) else {"inl": {"inl": true.index(False)}}
    if [] in formula:
        return NO
    clauses = {i + 1: c for i, c in enumerate(formula)}
    for place, step in enumerate(answer["inr"]):
        if "inr" in step:
            for i in step["inr"]:
                clauses.pop(i, None)
            continue
        number, (clause, hints) = step["inl"]
        false = {(b, v) for b, v in clause}
        for h in hints:
            left = {(b, v) for b, v in clauses.get(h, [])} - false
            if h not in clauses or len(left) > 1:
                return {"inl": {"inr": place}}
            if not left:
                break
            (b, v), = left
            false.discard((b, v))
            false.add((not b, v))
        else:
            return {"inl": {"inr": place}}
        if not clause:
            return NO
        clauses[number] = clause
    return {"inl": {"inr": len(answer["inr"])}}


def random_formula(r, variables, clauses):
    return [[[r.random() < 0.5, v] for v in r.sample(range(variables), 3)] for _ in range(clauses)]


def pigeons(n):
    """n + 1 pigeons do not fit into n holes."""
    return ([[[True, n * p + h] for h in range(n)] for p in range(n + 1)]
            + [[[False, n * p + h], [False, n * q + h]] for h in range(n) for p, q in itertools.combinations(range(n + 1), 2)])


def damaged(r, formula, answer):
    """The same answer with one thing changed: a hint, a literal, a step or a clause of the formula."""
    formula, answer = json.loads(json.dumps([formula, answer]))
    if "inl" in answer:
        r.choice(answer["inl"])[0] ^= True
        return formula, answer
    steps = answer["inr"]
    added = [s["inl"] for s in steps if "inl" in s]
    kind = r.randrange(6)
    if kind == 0:
        hints = r.choice(added)[1][1]
        hints.pop(r.randrange(len(hints)))
    elif kind == 1:
        hints = r.choice(added)[1][1]
        hints[r.randrange(len(hints))] = r.randrange(1, 2 * len(formula))
    elif kind == 2:
        hints = r.choice(added)[1][1]
        r.shuffle(hints)
    elif kind == 3:
        steps.pop(r.randrange(len(steps)))
    elif kind == 4:
        clause = r.choice(added)[1][0]
        if clause:
            clause.pop(r.randrange(len(clause)))
    else:
        r.choice(r.choice(formula))[0] ^= True
    return formula, answer


def satisfiable(formula):
    variables = sorted({v for c in formula for _, v in c})
    return any(all(holds(formula, dict(zip(variables, bits)))) for bits in itertools.product([False, True], repeat=len(variables)))


def check_sat(binary, solver):
    r = random.Random(767)
    small = [random_formula(r, 8, r.randrange(25, 60)) for _ in range(60)]
    formulas = small + [random_formula(r, 50, 230) for _ in range(6)] + [pigeons(n) for n in range(1, 7)] + [[], [[]], [[[True, 0]], []]]
    with ThreadPoolExecutor() as pool:
        answers = list(pool.map(lambda f: sat.ask(f, solver), formulas))
    cases = [(f, a, True) for f, a in zip(formulas, answers)]
    for f, a in zip(formulas, answers):
        if a["inl" if "inl" in a else "inr"]:
            cases += [(*damaged(r, f, a), False) for _ in range(6 if f in small else 2)]
    said = feijoa(binary, "sats", [[[f, a] for f, a, _ in cases]])
    for (f, a, right), b in zip(cases, said, strict=True):
        assert b == expected(f, a), (b, expected(f, a), f, a)
        assert not right or b == (YES if "inl" in a else NO), (b, f, a)
        if "inr" in b and max((v for c in f for _, v in c), default=0) < 12:
            assert satisfiable(f) == b["inr"], (f, a, b)
    refused = sum("inl" in b for b in said)
    kinds = [sum(b == x for b in said) for x in (YES, NO)]
    assert min(*kinds, refused) >= 20, (kinds, refused)
    print(f"     SAT: {kinds[0]} assignments and {kinds[1]} proofs accepted, {refused} damaged answers refused, as in Python")


def proved_bound(formula, steps):
    """`list_bound` in examples/checkers/RefutationBound.fj."""
    added = [s["inl"] for s in steps if "inl" in s]
    width = {i + 1: len(c) for i, c in enumerate(formula)}
    for i, (c, _) in added:
        width[i] = max(width.get(i, 0), len(c))
    size = max([len(formula) + len(added)] + [len(c) + len(hints) for _, (c, hints) in added])
    work = sum(1 + len(c) + sum(2 + width.get(h, 0) for h in hints) for _, (c, hints) in added)
    work += sum(1 + len(s["inr"]) for s in steps if "inr" in s)
    return (1 + len(formula) + work) * (116 + 34 * size)


def check_bound(binary, solver):
    r = random.Random(734)
    formulas = [random_formula(r, 8, 60) for _ in range(3)] + [pigeons(3), pigeons(4)]
    cases = [(f, sat.ask(f, solver)["inr"]) for f in formulas] + [(f, a["inr"]) for f, a in (chain(5), chain(40), long_clause(30))]
    cases += [(f, damaged(r, f, {"inr": p})[1]["inr"]) for f, p in cases[:4]]
    with ThreadPoolExecutor() as pool:
        ran = list(pool.map(lambda c: feijoa(binary, "refute_list", list(c), "--steps"), cases))
    # `four_bound`, in the same file, computes this number.
    four = [[[True, 1], [True, 2]], [[True, 1], [False, 2]], [[False, 1], [True, 2]], [[False, 1], [False, 2]]]
    assert proved_bound(four, [{"inl": [5, [[[True, 1]], [1, 2]]]}, {"inl": [6, [[], [5, 3, 4]]]}]) == 8640
    shares = [proved_bound(*case) / out["steps"] for case, out in zip(cases, ran)]
    assert min(shares) >= 1, shares
    accepted = [s for s, out in zip(shares, ran) if out["result"] == {"inr": None}]
    assert len(accepted) >= 8, ran
    print(f"     steps: the proved bound is {min(accepted):.1f} to {max(accepted):.1f} times the steps of {len(accepted)} proofs")


# Colours

def check_colours(binary, solver):
    ring = [[0, 1], [1, 2], [2, 3], [3, 4], [4, 0]]
    groetzsch = ring + [[i, 5 + j] for a, b in ring for i, j in ((a, b), (b, a))] + [[5 + i, 10] for i in range(5)]
    def question(case):
        k, graph, says = case
        answer = sat.ask(feijoa(binary, "formula", [[k, graph]]), solver)
        assert feijoa(binary, "colours", [[k, graph], answer]) == says, (k, graph)
        # The proof about three colours is false for the graph without its last edge, which has such a colouring.
        if (k, graph) == (3, groetzsch):
            assert "inl" in feijoa(binary, "colours", [[k, graph[:-1]], answer])
    with ThreadPoolExecutor() as pool:
        list(pool.map(question, [(2, ring, NO), (3, groetzsch, NO), (4, groetzsch, YES)]))
    print("     colours: a ring has no colouring with two, and the Grötzsch graph none with three and one with four")


# Shortest paths

def network(n, seed=1):
    # A path through the vertices 0 to n - 1 makes the walk long, and 2 n random edges go with it. Vertex n + 1 has an
    # edge into the graph and none out of it. Names are spread out, as a caller's would be.
    r = random.Random(seed)
    edges = [(i, i + 1, r.randrange(3)) for i in range(n - 1)]
    edges += [(r.randrange(n), r.randrange(n), r.randrange(3 * n)) for _ in range(2 * n)]
    edges.append((n + 1, 0, 1))
    r.shuffle(edges)
    return [(7 * u + 3, 7 * v + 3, w) for u, v, w in edges], 3, 7 * (n - 1) + 3, 7 * (n + 1) + 3


def dijkstra(g, s):
    out = {}
    for i, (u, v, w) in enumerate(g):
        out.setdefault(u, []).append((i, v, w))
    dist, last, heap = {}, {}, [(0, s, None)]
    while heap:
        d, u, i = heapq.heappop(heap)
        if u in dist:
            continue
        dist[u], last[u] = d, i
        for j, v, w in out.get(u, []):
            if v not in dist:
                heapq.heappush(heap, (d + w, v, j))
    return dist, last


def walk(g, last, t):
    ns = []
    while last[t] is not None:
        ns.append(last[t])
        t = g[last[t]][0]
    return ns[::-1]


def journey(n, name="right"):
    """A question about a graph with n vertices, an answer and its reason. All names but `right` and `no_way` are wrong."""
    g, s, t, lone = network(n)
    dist, last = dijkstra(g, s)
    ns, d, table = walk(g, last, t), dist[t], dict(dist)
    middle = g[ns[len(ns) // 2]][1]
    answer = {"inl": d}
    if name == "no_way":
        t, answer, ns = lone, {"inr": None}, []
    elif name == "false_no_way":
        answer, ns = {"inr": None}, []
    elif name == "too_small":
        answer = {"inl": d - 1}
    elif name == "too_large":
        answer = {"inl": d + 1}
    elif name == "broken_walk":
        del ns[len(ns) // 2]
    elif name == "short_walk":
        ns.pop()
    elif name == "no_such_edge":
        ns[-1] = len(g)
    elif name == "detour":
        # A walk that comes to some vertex the long way, with the weight that it has.
        k, i = next((k, i) for k, j in enumerate(ns) for i, (u, v, w) in enumerate(g)
                    if v == g[j][1] and u in dist and dist[u] + w > dist[v])
        ns = walk(g, last, g[i][0]) + [i] + ns[k + 1:]
        answer = {"inl": sum(g[j][2] for j in ns)}
    elif name == "large_entry":
        table[middle] += 1
    elif name == "missing_entry":
        del table[middle]
    elif name == "bad_start":
        table[s] = 1
    elif name == "empty_table":
        table = {}
    else:
        assert name == "right", name
    return [[[u, [v, w]] for u, v, w in g], s, t, answer, ns, [[v, x] for v, x in table.items()]]


WRONG_WALK = ["too_small", "too_large", "broken_walk", "short_walk", "no_such_edge"]
WRONG_TABLE = ["false_no_way", "detour", "large_entry", "missing_entry", "bad_start", "empty_table"]


def check_shortest(binary):
    names = ["right", "no_way", *WRONG_WALK, *WRONG_TABLE]
    cases = []
    for name in names:
        g, s, t, a, ns, table = journey(60, name)
        cases.append([[g, [s, [t, a]]], [ns, table]])
    for name, said in zip(names, feijoa(binary, "shortests", [cases]), strict=True):
        # The fault says which part of the reason is wrong.
        found = "right" if "inr" in said else "walk" if "inl" in said["inl"] else "table"
        wanted = "walk" if name in WRONG_WALK else "table" if name in WRONG_TABLE else "right"
        assert found == wanted, (name, said)
    print(f"     shortest paths: two right answers accepted, and {len(names) - 2} wrong ones refused for the right reason")


# For tests/steps.py

def chain(n):
    """x0, and each variable up to xn gives the next, but not xn. A proof by n small steps, and one long step at the end."""
    formula = [[[True, 0]]] + [[[False, i], [True, i + 1]] for i in range(n)] + [[[False, n]]]
    steps = []
    for i in range(n):
        steps.append({"inl": [n + 3 + i, [[[True, i + 1]], [n + 2 + i if i else 1, i + 2]]]})
        if i:
            steps.append({"inr": [n + 2 + i]})
    return [formula, {"inr": steps + [{"inl": [2 * n + 3, [[], [1, *range(2, n + 3)]]]}]}]


def long_clause(n):
    """One clause with n literals that the only step of the proof names n times, so that the work is the square of n."""
    formula = [[[True, i] for i in range(n)]] + [[[False, i]] for i in range(1, n)] + [[[False, 0]]]
    return [formula, {"inr": [{"inl": [n + 2, [[], [*range(2, n + 1), *[1] * n, n + 1]]]}]}]


if __name__ == "__main__":
    binary, solver = sys.argv[1], sat.find_solver()
    assert feijoa(binary, "sat", chain(5)) == NO
    with ThreadPoolExecutor() as pool:
        for done in [pool.submit(check_sat, binary, solver), pool.submit(check_bound, binary, solver), pool.submit(check_colours, binary, solver), pool.submit(check_shortest, binary)]:
            done.result()
