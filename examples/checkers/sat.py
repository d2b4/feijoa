"""Ask a SAT solver about a formula, and print its answer with the reason as `Programs.SatChecker` reads it.

    python3 examples/checkers/sat.py FORMULA.json [--solver CADICAL] [--feijoa]

FORMULA.json is a list of clauses, each a list of `[true, v]` ("v holds") and `[false, v]` ("v does not hold"), as
`CheckerExamples.Runs.formula` prints it. The answer is `{"inl": values}` or `{"inr": proof}`. With `--feijoa` it is a
term, for a proof in a Feijoa file.

The solver is CaDiCaL, which comes with Lean, in the `bin` folder of its toolchain. Nothing here has to be right for
the checker to be: a wrong reason is refused.
"""
import argparse
import json
import pathlib
import subprocess
import tempfile
import textwrap


def literal(x):
    # The file numbers variables from 1, and a minus sign is "does not hold".
    return [x > 0, abs(x) - 1]


def read_proof(text):
    """The steps of a proof in the LRAT format, as text."""
    steps = []
    for line in text.splitlines():
        words = line.split()
        if words[1] == "d":
            steps.append({"inr": [int(w) for w in words[2:-1]]})
        else:
            numbers = [int(w) for w in words]
            end = numbers.index(0)
            steps.append({"inl": [numbers[0], [[literal(x) for x in numbers[1:end]], numbers[end + 1:-1]]]})
    return steps


def ask(formula, solver):
    variables = max((v + 1 for c in formula for _, v in c), default=0)
    with tempfile.TemporaryDirectory() as scratch:
        question, proof = pathlib.Path(scratch, "formula.cnf"), pathlib.Path(scratch, "proof.lrat")
        question.write_text(f"p cnf {variables} {len(formula)}\n" + "".join(
            " ".join(str(v + 1 if b else -v - 1) for b, v in c) + " 0\n" for c in formula))
        r = subprocess.run([solver, "-q", "--lrat", "--no-binary", question, proof], capture_output=True, text=True)
        if r.returncode == 10:
            values = [int(w) for line in r.stdout.splitlines() if line.startswith("v") for w in line.split()[1:]]
            return {"inl": [literal(x) for x in values if x]}
        if r.returncode == 20:
            return {"inr": read_proof(proof.read_text())}
        raise RuntimeError(f"the solver gave exit {r.returncode}: {r.stdout}{r.stderr}")


def listed(items):
    return "".join(f"cons {x} (" for x in items) + "nil" + ")" * len(items)


def clause_term(c):
    return listed([f"({str(b).lower()}, {v})" for b, v in c])


def step_term(s):
    if "inr" in s:
        return f"(inr ({listed(s['inr'])}))"
    number, (clause, hints) = s["inl"]
    return f"(inl ({number}, ({clause_term(clause)}, {listed(hints)})))"


def answer_term(a):
    """The answer as a Feijoa term."""
    return clause_term(a["inl"]) if "inl" in a else listed([step_term(s) for s in a["inr"]])


def find_solver():
    r = subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True, check=True)
    return pathlib.Path(r.stdout.strip(), "bin", "cadical")


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("formula")
    a.add_argument("--solver", default=None)
    a.add_argument("--feijoa", action="store_true")
    a = a.parse_args()
    answer = ask(json.loads(pathlib.Path(a.formula).read_text()), a.solver or find_solver())
    print("\n".join(textwrap.wrap(answer_term(answer), 116)) if a.feijoa else json.dumps(answer))
