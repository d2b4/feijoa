"""`feijoa extract --steps-module` and `--counted-by`: the counting functions that proofs of cost are about (ADR-33).

    python3 tests/counted.py .bazel/bin/bin/feijoa      from the repository root, in under a minute

`countedByFromFiles_sound` proves what an accepted function says. This tests what no theorem says:

- the module that --steps-module writes is accepted, for a program with each kind of loop and operation,
- the function in it, extracted and run, returns the result and the steps that --run --steps prints,
- a function that is not the generated one is refused, and the message says which part differs,
- the text of the module grows no faster than the program,
- a chain of 400 calls is accepted too, and its module leaves out no type. With types left out, the elaborator took
  time that grew with the third power of the length (#603): 46 s for this chain, which now takes 1.5 s."""
import json, os, pathlib, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

FEIJOA = str(pathlib.Path(sys.argv[1]).resolve())
QUEUE = "examples/program_cost/Queue.fj"

SERVICES = "examples/services/Runs.fj"
LIMITER = ("--entry", "ServiceExamples.Runs.limits_list", "--steps-module", "ServiceExamples.LimiterSteps")

def feijoa(file, *args, roots=(), command="extract"):
    dirs = [a for r in ("lib", *roots) for a in ("--root", str(r))]
    return subprocess.run([FEIJOA, command, *dirs, str(file), *args], capture_output=True, text=True, timeout=300)

def ok(r):
    assert r.returncode == 0, (r.args[1:], r.returncode, r.stderr[:2000])
    return r.stdout

# file, entry, arguments
CASES = [
    (QUEUE, "CostExamples.Queue.answers_nat", [[{"inl": 3}, {"inl": 4}, {"inr": None}, {"inr": None}, {"inr": None}]]),
    # Loops with an argument that changes, with a function as their result, and with two results.
    ("examples/surface/StepCounts.fj", "Surface.StepCounts.alternate", [30, 3]),
    ("examples/surface/StepCounts.fj", "Surface.StepCounts.merged", [[0, 2, 4, 9], [1, 3, 5]]),
    ("examples/surface/StepCounts.fj", "Surface.StepCounts.schedule", [20, [[1, 3], [2, 0], [3, 9]]]),
    ("examples/surface/ListRecursion.fj", "Surface.ListRecursion.union", [[0, 2, 4, 9], [1, 2, 5]]),
    # Searches that stop early.
    ("examples/surface/ListRecursion.fj", "Surface.ListRecursion.last_multiple", [7, 30]),
    ("examples/surface/ListRecursion.fj", "Surface.ListRecursion.passed_multiple", [7, 30]),
    # Division, powers and pairs of numbers.
    ("examples/surface/Primes.fj", "Surface.Primes.gcd", [84, 36]),
    ("lib/Foundations/Naturals.fj", "Foundations.Naturals.nat_pow", [3, 13]),
    ("examples/surface/LetSharing.fj", "Surface.LetSharing.add_half", [9, [1, 2, 3]]),
    # A map as an argument, so functions in pairs, and definitions in the thousands of lines.
    ("examples/finite_maps/Distinct.fj", "MapExamples.Distinct.distinct_words", [[[1, 2], [3], [1, 2], []]]),
]

def round_trip(case, tmp):
    file, entry, args = case
    root = tmp / entry
    (root / "Generated").mkdir(parents=True)
    module, name = entry.rsplit(".", 1)
    counter = f"Generated.Steps.{name}_steps"
    ok(feijoa(file, "--entry", entry, "--steps-module", "Generated.Steps", "--output", str(root / "Generated/Steps.fj")))
    # The program's own folder, under the names of its modules.
    if not file.startswith("lib/"):
        os.symlink(pathlib.Path(file).parent.resolve(), root / module.split(".")[0])
    both = root / "Generated/Both.fj"
    both.write_text(f"module Generated.Both\nimport {module}\nimport Generated.Steps\n")
    said = ok(feijoa(both, "--entry", entry, "--counted-by", counter, roots=[root]))
    assert said == f"ok: '{counter}' counts the steps of '{entry}'\n", said
    want = json.loads(ok(feijoa(file, "--entry", entry, "--steps", "--run", json.dumps(args))))
    got = json.loads(ok(feijoa(both, "--entry", counter, "--run", json.dumps(args), roots=[root])))
    assert got == [want["steps"], want["result"]], (entry, got, want)
    return want["steps"]

STEPS = pathlib.Path("examples/program_cost/QueueSteps.fj").read_text()
ENTRY, COUNTER = "CostExamples.Queue.answers_nat", "CostExamples.QueueSteps.answers_nat_steps"

def replaced(old, new, text=STEPS):
    assert text.count(old) >= 1, old
    return text.replace(old, new, 1)

LIB_STEPS = pathlib.Path("lib/Programs/Steps.fj").read_text()
# What is wrong, the queue's module of steps, the library's module, the counter to check, and what the message says.
last = STEPS.index("def answers_nat_steps (")
REFUSED = [
    ("one step too few in the first loop", replaced(" 6 (x3 (", " 5 (x3 ("), None, COUNTER, "loop 1 of"),
    ("one step too few in the last definition", STEPS[:last] + replaced(" 16 (@bnd", " 15 (@bnd", STEPS[last:]), None, COUNTER,
     f"'{COUNTER}' is not the function that counts"),
    ("a wrong result", STEPS[:last] + replaced("(snd x1) (nil", "(nil : List (Sum Nat Unit)) (nil", STEPS[last:]), None,
     COUNTER, f"'{COUNTER}' is not the function that counts"),
    ("a definition between two loops", replaced("def answers_nat_steps_loop2", "def between : Nat := 0\n\ndef answers_nat_steps_loop2"),
     None, COUNTER, "loop 1 of"),
    ("one of its loops", STEPS, None, COUNTER + "_loop3", "is not the function that counts"),
    ("the program itself", STEPS, None, ENTRY, "is not the function that counts"),
    # `tick` that forgets the steps: the module is the generated one, and counts nothing.
    ("another tick in the library", STEPS, replaced("(add n (fst m), snd m)", "(fst m, snd m)", LIB_STEPS), COUNTER,
     "'Programs.Steps.tick' is not the function that"),
]

def refusal(case, tmp):
    what, steps, lib, counter, message = case
    root = tmp / re.sub(r"\W", "_", what)
    (root / "CostExamples").mkdir(parents=True)
    (root / "CostExamples/Queue.fj").write_text(pathlib.Path(QUEUE).read_text())
    (root / "CostExamples/QueueSteps.fj").write_text(steps)
    both = root / "CostExamples/Both.fj"
    both.write_text("module CostExamples.Both\nimport CostExamples.Queue\nimport CostExamples.QueueSteps\n")
    lib_root = "lib"
    if lib:
        lib_root = root / "lib"
        (lib_root / "Programs").mkdir(parents=True)
        for d in pathlib.Path("lib").iterdir():
            if d.is_dir() and d.name != "Programs":
                os.symlink(d.resolve(), lib_root / d.name)
        (lib_root / "Programs/Steps.fj").write_text(lib)
    r = subprocess.run([FEIJOA, "extract", "--json", "--root", str(lib_root), "--root", str(root), str(both),
                        "--entry", ENTRY, "--counted-by", counter], capture_output=True, text=True, timeout=300)
    assert r.returncode == 1 and r.stdout == "" and "NOT_COUNTED" in r.stderr and message in r.stderr, (what, r)

def text_size(tmp, name, body):
    f = tmp / f"{name}.fj"
    f.write_text(f"module {name}\nimport Foundations.Naturals\n{body}\n")
    return len(ok(feijoa(f, "--entry", f"{name}.go", "--steps-module", "Generated.Steps")))

def chain(n):  # a call in each of `n` arguments of additions
    return "def go (f : Nat) : Nat := " + "add (nat_mod f 7) (" * n + "f" + ")" * n
def powers(n):  # `n` powers inside one another, which were once written twice each
    return "def go (a : Nat) : Nat := " + "nat_pow a (" * n + "a" + ")" * n

# The functions of `Programs.Steps` that work for every type.
UNTYPED = re.compile(r"(?<![@.\w])(tick|bnd|resume|stop_twice|stop_fold)\b")

def long_chain(tmp):  # its counting function is not run: extracting that one takes 50 s (#631)
    (tmp / "Long/Generated").mkdir(parents=True)
    program, steps, both = (tmp / "Long" / p for p in ("Chain.fj", "Generated/Steps.fj", "Generated/Both.fj"))
    program.write_text(f"module Chain\nimport Foundations.Naturals\n{chain(400)}\n")
    ok(feijoa(program, "--entry", "Chain.go", "--steps-module", "Generated.Steps", "--output", str(steps)))
    both.write_text("module Generated.Both\nimport Chain\nimport Generated.Steps\n")
    ok(feijoa(both, "--entry", "Chain.go", "--counted-by", "Generated.Steps.go_steps", roots=[tmp / "Long"]))
    return steps.read_text()

with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(os.cpu_count()) as pool:
    tmp = pathlib.Path(d)
    trips = [pool.submit(round_trip, case, tmp) for case in CASES]
    refusals = [pool.submit(refusal, case, tmp) for case in REFUSED]
    sizes = {(f, n): pool.submit(text_size, tmp, f"{f.__name__.capitalize()}{n}", f(n)) for f in (chain, powers) for n in (10, 20, 40)}
    long = pool.submit(long_chain, tmp)
    queue = pool.submit(feijoa, QUEUE, "--entry", ENTRY, "--steps-module", "CostExamples.QueueSteps")
    limiter = pool.submit(feijoa, SERVICES, *LIMITER, roots=["examples/services"])
    for case, t in zip(CASES, trips):
        print(f"  {case[1]:42} {t.result():>7} steps, counted by its generated function")
    for t in refusals:
        t.result()
    for text in (STEPS, long.result()):
        assert "@bnd " in text and not UNTYPED.search(text), UNTYPED.search(text)
    assert ok(queue.result()) == STEPS, "write examples/program_cost/QueueSteps.fj again (examples/program_cost/README.md)"
    assert ok(limiter.result()) == pathlib.Path("examples/services/LimiterSteps.fj").read_text(), \
        "write examples/services/LimiterSteps.fj again (examples/services/README.md)"
    for f in (chain, powers):
        a, b, c = (sizes[f, n].result() for n in (10, 20, 40))
        assert c - b <= 2.5 * (b - a), (f.__name__, a, b, c)

    # What the options write besides, and how they are refused.
    out = tmp / "Out.fj"
    said = json.loads(ok(feijoa(QUEUE, "--json", "--entry", ENTRY, "--steps-module", "CostExamples.QueueSteps", "--output", str(out))))
    assert said == {"status": "ok", "entry": ENTRY, "output": str(out), "counter": COUNTER} and out.read_text() == STEPS, said
    for flags, code, message in [
        (["--steps-module"], 2, "missing argument for --steps-module"),
        (["--counted-by"], 2, "missing argument for --counted-by"),
        (["--steps-module", "M", "--run", "[]"], 2, "--steps-module cannot be combined"),
        (["--steps-module", "M", "--counted-by", "M.f"], 2, "--steps-module cannot be combined"),
        (["--counted-by", "M.f", "--output", "x"], 2, "--counted-by cannot be combined"),
        (["--counted-by", "steps"], 2, "INVALID_ENTRY"),
        (["--counted-by", "CostExamples.Queue.missing"], 1, "ENTRY_NOT_FOUND"),
        # This program does not import the functions that count.
        (["--counted-by", ENTRY], 1, "NOT_COUNTED"),
    ]:
        r = feijoa(QUEUE, "--entry", ENTRY, *flags)
        assert r.returncode == code and r.stdout == "" and message in r.stderr, (flags, r)
print(f"OK: {len(CASES)} generated counting functions agree with --steps, and {len(REFUSED)} wrong ones are refused")
