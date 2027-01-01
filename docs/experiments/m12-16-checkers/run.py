#!/usr/bin/env python3
"""Time the checkers of examples/checkers beside checkers written by hand in Lean and the one that comes with Lean.

Usage: python3 docs/experiments/m12-16-checkers/run.py [DIRECTORY]

With a DIRECTORY, the compiled programs are kept there and used again.

Run it from the repository's root after `bash scripts/bazel.sh build //:feijoa`. It takes about two minutes. CaDiCaL
writes the proofs. A time is that of the test alone, without reading the files, the best of three runs. The last table
is about whole programs, which read JSON.
"""
import concurrent.futures
import json
import os
import pathlib
import random
import subprocess
import sys
import tempfile
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FEIJOA = os.environ.get("FEIJOA", ROOT / ".bazel/bin/bin/feijoa")
TMP = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp()).resolve()
LEAN = subprocess.run(["bash", "scripts/bazel.sh", "run", "//:lean_env", "--", "lean", "--print-prefix"],
                      cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip() + "/bin"
sys.path[:0] = [str(ROOT / "tests"), str(ROOT / "examples/checkers")]
import checkers
import sat

HASH = """module Timed.Hash
import Programs.KeyEq
import Programs.HashMap
import Programs.Checker
import Programs.Clauses
import Programs.Refutation
import Programs.SatChecker
def sat_hash : Formula -> Sum (List Literal) (List Step) -> Sum (Sum Nat Nat) Bool := solved (hash_map nat_keys nat_hash)
"""
SAID = '''
def said : Sum (Sum Nat Nat) Bool → String
  | .inr true => "satisfiable"
  | .inr false => "accepted"
  | .inl _ => "refused"
def main (a : List String) : IO UInt32 := timed a (fun c p => said (exported c (.inr p)))
'''
FOUND = '''
def main (a : List String) : IO UInt32 :=
  timedShortest a (fun g s t a ns l => match exported g s t a ns l with | .inl _ => "refused" | .inr _ => "accepted")
'''
PROGRAMS = ["sat", "sat_hash", "hand_sat", "lean_sat", "shortest", "hand_shortest", "sat_json"]


def build(name):
    driver, hand = (HERE / "Driver.lean").read_text(), (HERE / "Hand.lean").read_text()
    out = TMP / f"{name}.lean"
    if (TMP / name).exists():
        return f"{name}: kept"
    entry = {"sat": "CheckerExamples.Runs.sat", "sat_json": "CheckerExamples.Runs.sat", "sat_hash": "Timed.Hash.sat_hash",
             "shortest": "CheckerExamples.Runs.shortest"}.get(name)
    if entry:
        file = TMP / "Timed/Hash.fj" if name == "sat_hash" else "examples/checkers/Runs.fj"
        subprocess.run([FEIJOA, "extract", "--root", "lib", "--root", "examples/checkers", "--root", TMP, file, "--entry", entry,
                        "--output", out], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
        if name != "sat_json":
            text = out.read_text()
            out.write_text(text[:text.index("def main (args")] + driver + (FOUND if name == "shortest" else SAID))
    elif name == "lean_sat":
        out.write_text("import Std.Tactic.BVDecide.LRAT\nimport Std.Sat.CNF\n" + driver + (HERE / "Standard.lean").read_text())
    else:
        out.write_text("import Std.Data.HashMap\n" + driver + hand + "\ndef main (a : List String) : IO UInt32 := " + (
            "timed a hand" if name == "hand_sat" else 'timedShortest a (fun g s t a ns l => if handShortest g s t a ns l then "accepted" else "refused")'))
    start = time.perf_counter()
    subprocess.run([f"{LEAN}/lean", "-c", f"{name}.c", f"{name}.lean"], cwd=TMP, check=True)
    subprocess.run([f"{LEAN}/leanc", "-O3", "-o", name, f"{name}.c"], cwd=TMP, check=True)
    return f"{name}: {out.stat().st_size // 1024} KB of Lean, compiled in {time.perf_counter() - start:.0f} s"


def best(name, *files):
    times = []
    for _ in range(3):
        said, ms, _ = subprocess.run([TMP / name, *files], check=True, capture_output=True, text=True).stdout.split()
        assert said in ("accepted", "true"), (name, files, said)
        times.append(int(ms))
    return min(times)


def whole(args):
    # `time` starts the program, because one that Python starts would count the memory of this script as its own.
    p = subprocess.run(["/usr/bin/time", "-f", "%e s, %M", TMP / "sat_json"], input=args, capture_output=True, check=True)
    seconds, memory = p.stderr.decode().split(", ")
    return f"{seconds}, {int(memory) // 1024} MB"


def main():
    (TMP / "Timed").mkdir(parents=True, exist_ok=True)
    (TMP / "Timed/Hash.fj").write_text(HASH)
    r = random.Random(1)
    formulas = {"random, 250 variables": checkers.random_formula(r, 250, 1120), "9 pigeons, 8 holes": checkers.pigeons(8),
                "10 pigeons, 9 holes": checkers.pigeons(9)}
    with concurrent.futures.ThreadPoolExecutor() as pool:
        answers = pool.map(lambda f: sat.ask(f, f"{LEAN}/cadical"), formulas.values())
        for line in pool.map(build, PROGRAMS):
            print(line)
        answers = list(answers)
    print("\n| Formula | Steps | Hints | `sat`, tree | over the hash map | by hand in Lean | Lean's checker | Whole `sat`, with its JSON |")
    print("| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    for (name, f), a in zip(formulas.items(), answers):
        assert "inr" in a, name
        cnf, lrat = TMP / "f.cnf", TMP / "f.lrat"
        number = lambda c: " ".join(str(v + 1 if b else -v - 1) for b, v in c)
        cnf.write_text("p cnf 1 1\n" + "".join(number(c) + " 0\n" for c in f))
        line = lambda s: (f"{s['inl'][0]} {number(s['inl'][1][0])} 0 {' '.join(map(str, s['inl'][1][1]))} 0" if "inl" in s
                          else f"1 d {' '.join(map(str, s['inr']))} 0")
        lrat.write_text("".join(" ".join(line(s).split()) + "\n" for s in a["inr"]))
        text = json.dumps([f, a], separators=(",", ":")).encode()
        hints = sum(len(s["inl"][1][1]) for s in a["inr"] if "inl" in s)
        times = [f"{best(p, cnf, lrat)} ms" for p in PROGRAMS[:4]]
        print(f"| {name} | {len(a['inr']):,} | {hints:,} | {' | '.join(times)} | {len(text) // 10 ** 6} MB: {whole(text)} |", flush=True)
    print("\n| Graph | `shortest`, tree | by hand in Lean |\n| --- | ---: | ---: |")
    for n in (10000, 100000):
        g, s, t, a, ns, table = checkers.journey(n)
        question = TMP / "g.txt"
        question.write_text("\n".join(" ".join(map(str, l)) for l in (
            [x for u, (v, w) in g for x in (u, v, w)], [s, t, a["inl"]], ns, [x for p in table for x in p])) + "\n")
        print(f"| {n:,} vertices, {len(g):,} edges | {best('shortest', question)} ms | {best('hand_shortest', question)} ms |", flush=True)


if __name__ == "__main__":
    main()
