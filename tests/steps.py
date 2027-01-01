"""`feijoa extract --run --steps`: what it prints, and how the steps of a few programs grow (ADR-33).

    python3 tests/steps.py .bazel/bin/bin/feijoa      from the repository root, in a few seconds

FeijoaTests/Steps.lean compares the counts of small programs with counts made by hand. This runs whole
programs from examples/. Each runs at the sizes N, 2N and 4N and fails

- when its steps grow faster than the declared power of N, by the rule in tests/growth.py, or
- when it takes more steps for each unit of N^p than its ceiling, which is about a quarter above the count at
  the time of writing. A change that makes a program take more has to say why it raises the ceiling. A change
  that makes it take much less should lower it.

The counts are the same on every machine, so a failure is never noise."""
import json, os, pathlib, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from growth import ladder_failure
import checkers

FEIJOA = sys.argv[1]
COUNTS, LISTS, NUMBERS, SHARING, FIN = (f"examples/surface/{f}.fj" for f in
                                   ("StepCounts", "ListRecursion", "Primes", "LetSharing", "FinLoops"))
MATRICES = "examples/matrices/Product.fj"
SERVICES = "examples/services/Runs.fj"
CHECKERS = "examples/checkers/Runs.fj"

def feijoa(file, entry, args, *flags):
    return subprocess.run([FEIJOA, "extract", "--root", "lib", "--root", "examples/services", "--root", "examples/checkers", file, "--entry", entry, *flags, "--run", "-"],
                          input=json.dumps(args), capture_output=True, text=True, timeout=120)

def counted(file, entry, args, *flags):
    r = feijoa(file, entry, args, "--steps", *flags)
    assert r.returncode == 0, (entry, r.returncode, r.stderr)
    out = json.loads(r.stdout)
    assert list(out) == ["result", "steps"], (entry, r.stdout[:200])
    return out

def peak(file, entry, args):
    """What `--run` prints, and its peak memory in MB."""
    p = subprocess.Popen([FEIJOA, "extract", "--root", "lib", file, "--entry", entry, "--run", json.dumps(args)],
                         stdout=subprocess.PIPE, text=True)
    out = p.stdout.read().strip()
    _, status, usage = os.wait4(p.pid, 0)
    p.returncode = os.waitstatus_to_exitcode(status)
    return p.returncode, out, usage.ru_maxrss // 1024

def fibonacci(n):  # two neighbours, for which Euclid's algorithm takes about n turns
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return [b, a]

evens_odds = lambda n: [list(range(0, 2 * n, 2)), list(range(1, 2 * n, 2))]
def matrices(n):  # two of n by n
    return [n, [[i + j for j in range(n)] for i in range(n)], [[i * j for j in range(n)] for i in range(n)]]

jobs = [[1, 3], [2, 0], [3, 9], [4, 20], [5, 2]]

# file, entry, arguments for the size n, N, p, ceiling on the steps for each unit of n^p
CASES = [
    (COUNTS, "Surface.StepCounts.alternate", lambda n: [n, 3], 50, 1, 7.5),
    (COUNTS, "Surface.StepCounts.merged", evens_odds, 50, 1, 40),
    (COUNTS, "Surface.StepCounts.answers", lambda n: [[1] * n + [0] * n], 50, 1, 73),
    (COUNTS, "Surface.StepCounts.schedule", lambda n: [n, jobs], 50, 1, 48),
    (COUNTS, "Surface.StepCounts.reverse_slowly", lambda n: [list(range(n))], 50, 2, 2.6),
    (COUNTS, "Surface.StepCounts.copied", lambda n: [n, 3], 50, 1, 5.5),
    (LISTS, "Surface.ListRecursion.merged", evens_odds, 50, 1, 40),
    (LISTS, "Surface.ListRecursion.merged_picked", evens_odds, 50, 1, 50),
    (LISTS, "Surface.ListRecursion.union", evens_odds, 50, 1, 48),
    (LISTS, "Surface.ListRecursion.last_multiple", lambda n: [10 ** 9 + 7, n], 50, 1, 28),
    (LISTS, "Surface.ListRecursion.passed_multiple", lambda n: [10 ** 9 + 7, n], 50, 1, 32),
    (NUMBERS, "Surface.Primes.gcd", fibonacci, 50, 1, 36),
    # Looking up each entry of a list of rows by its position would take the fourth power (#691).
    (MATRICES, "MatrixExamples.Product.product", matrices, 5, 3, 19),
    # A recursion over Fin n has to run as a loop. Without that, each would take a power of n more (#615).
    (FIN, "Surface.FinLoops.sum_squares", lambda n: [n], 50, 1, 65),
    (FIN, "Surface.FinLoops.repeat_squares", lambda n: [n], 50, 2, 72),
    (FIN, "Surface.FinLoops.repeat_fin", lambda n: [n], 50, 2, 34),
    # A loop that replaces a recursion may not repeat work: the number of turns, or the start, computed at each use, would
    # take the second power here. So would a loop that runs on where the recursion stops (#756).
    (FIN, "Surface.FinLoops.reuse", lambda n: [n, n], 50, 1, 43),
    (FIN, "Surface.FinLoops.reuse_from", lambda n: [n, n], 50, 1, 47),
    (FIN, "Surface.FinLoops.stops_early", lambda n: [n, n], 50, 1, 17),
    # Services on bytes (#715). A queue of n times that is turned round to look at the first one takes the second
    # power.
    (SERVICES, "ServiceExamples.Runs.day_tree", lambda n: [n], 25, 1, 10600),
    (SERVICES, "ServiceExamples.Runs.ticks_tree", lambda n: [n, n, n], 50, 1, 1700),
    # Checkers of answers (#767). A proof with n small steps and one of length n, and a graph with n vertices and 3n
    # edges. A test that went through the whole list of clauses or edges for each hint would take the second power.
    (CHECKERS, "CheckerExamples.Runs.sat", checkers.chain, 50, 1, 18000),
    (CHECKERS, "CheckerExamples.Runs.shortest", checkers.journey, 50, 1, 11500),
    # Each would take far more steps if a value named with `let` were computed again at each use (#593).
    (SHARING, "Surface.LetSharing.halve_often", lambda n: [n], 50, 1, 105),
    (SHARING, "Surface.LetSharing.count_from_zero", lambda n: [n], 50, 1, 15),
    (SHARING, "Surface.LetSharing.add_half", lambda n: [n, list(range(n))], 50, 1, 17),
    (SHARING, "Surface.LetSharing.run_halver", lambda n: [n], 50, 1, 52),
]

def failure(case, counts):
    _, entry, _, _, p, ceiling = case
    why = ladder_failure(entry, counts, p)
    if why:
        return why
    n, steps = counts[-1]
    if steps > ceiling * n ** p:
        return f"{entry}: {steps} steps at {n} are {steps / n ** p:.1f} for each unit of N^{p}, above the ceiling {ceiling}"
    return None

LONG_LIST = """module LongList
def upto (n : Nat) : List Nat := match n with | zero => nil | succ k => cons k (upto k) end
def fold_changing (xs : List Nat) (a : Nat) : Nat := match xs with | nil => a | cons _ t => fold_changing t (succ a) end
def count (n : Nat) : Nat := fold_changing (upto n) 0
"""

with ThreadPoolExecutor(os.cpu_count()) as pool, tempfile.TemporaryDirectory() as scratch:
    long_list = pathlib.Path(scratch, "LongList.fj")
    long_list.write_text(LONG_LIST)
    tasks = [[(case[3] * k, pool.submit(counted, case[0], case[1], case[2](case[3] * k))) for k in (1, 2, 4)]
             for case in CASES]
    plain = [pool.submit(feijoa, case[0], case[1], case[2](case[3])) for case in CASES]
    again = pool.submit(counted, *CASES[1][:2], evens_odds(50), "--timeout-ms", "60000")
    # A loop this long ran out of stack while a turn's call was not the last thing that the turn did (#627).
    long_loops = [
        pool.submit(counted, COUNTS, "Surface.StepCounts.alternate", [12 * 10 ** 6, 3]),
        pool.submit(counted, LISTS, "Surface.ListRecursion.last_multiple", [10 ** 9 + 7, 10 ** 6]),
    ]
    in_constant_memory = pool.submit(peak, COUNTS, "Surface.StepCounts.alternate", [2 * 10 ** 7, 3])
    plain_long_loops = [
        # Each turn has work left after the call, so this one takes 250 bytes of stack a turn, and 1 GB in all.
        pool.submit(feijoa, SHARING, "Surface.LetSharing.count_from_zero", [4 * 10 ** 6]),
        pool.submit(feijoa, str(long_list), "LongList.count", [8 * 10 ** 6]),
    ]
    results = [[(n, t.result()) for n, t in row] for row in tasks]
    ladders = [[(n, r["steps"]) for n, r in row] for row in results]

    # The result is the one that --run prints without --steps, and the count is the same in each run.
    for case, row, run in zip(CASES, results, plain):
        assert run.result().returncode == 0 and json.loads(run.result().stdout) == row[0][1]["result"], case[1]
    assert again.result() == results[1][0][1], (again.result()["steps"], ladders[1])
    assert [r.result()["result"] for r in long_loops] == [3, 0]
    assert [(r.result().returncode, r.result().stdout.strip()) for r in plain_long_loops] == [(0, "[4000000,4000000]"), (0, "8000000")], \
        [r.result() for r in plain_long_loops]
    code, out, megabytes = in_constant_memory.result()
    assert (code, out) == (0, "3") and megabytes < 100, (code, out, megabytes)

for case, counts in zip(CASES, ladders):
    n, steps = counts[-1]
    print(f"  {case[1]:42} {' '.join(f'{s:>9}' for _, s in counts)}   {steps / n ** case[4]:6.1f} of {case[5]} for each N^{case[4]}")
failures = [why for case, counts in zip(CASES, ladders) if (why := failure(case, counts))]
assert not failures, "\n".join(failures)

# Negative controls: a quadratic program declared linear, and one that takes twice the steps.
slow = next(i for i, c in enumerate(CASES) if c[1].endswith("reverse_slowly"))
why = failure((*CASES[slow][:4], 1, 10 ** 9), ladders[slow])
assert why and "exceeds the bound 2.5" in why, why
why = failure(CASES[1], [(n, 2 * s) for n, s in ladders[1]])
assert why and "above the ceiling" in why, why

# Errors are those of --run, and --steps needs it.
for flags in ([], ["--json"]):
    bad = [feijoa(COUNTS, "Surface.StepCounts.alternate", [1], *flags, *more) for more in ([], ["--steps"])]
    assert bad[0].returncode == bad[1].returncode == 1 and bad[0].stdout == bad[1].stdout == "", bad
    assert "INVALID_RUN_INPUT" in bad[0].stderr and bad[0].stderr == bad[1].stderr, bad
    r = subprocess.run([FEIJOA, "extract", COUNTS, "--entry", "Surface.StepCounts.alternate", "--steps", *flags],
                       capture_output=True, text=True, timeout=120)
    assert r.returncode == 2 and r.stdout == "" and "USAGE_ERROR" in r.stderr and "--steps requires --run" in r.stderr, r
print("OK: the steps of extracted programs grow as declared")
