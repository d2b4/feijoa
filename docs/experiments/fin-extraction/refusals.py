"""How long an extractor takes for deeply nested programs, for docs/design/finite-types-in-programs.md:
python3 refusals.py PROGRAM... It writes programs with 6, 12 and 24 levels around one of three functions: `bad` cannot be
extracted, and `fins` and `slots`, which have an argument whose type is a recursion on `n`, can be for a known `n`. It
prints the seconds for each program, or `over 20`, where it was stopped. It checks the result of a run.
Then it prints what each program gives for `ORDER`, where a value that cannot be translated may not be needed."""
import os, subprocess, sys, tempfile, time

LEVELS = (6, 12, 24)
SHAPES = ("same", "chain", "both", "pairs", "args", "lets", "twice")
def module(base, n):
    s = ["module Nested",
         "def Dec (A : U 0) : U 0 := Sum A (A -> Empty)",
         "def sel (P : U 0) (d : Dec P) (m : Nat) : Nat := match d with | inl p => succ m | inr np => m end",
         "def yes (n : Nat) : Dec (Trunc Nat) := inl (inTrunc n)",
         "def bad (n : Nat) : Nat := sel (Trunc Nat) (yes n) n",
         "def add (n m : Nat) : Nat := match n with | zero => m | succ k => succ (add k m) end",
         "def dbl (n : Nat) : Nat := add n n",
         "def pred (n : Nat) : Nat := match n with | zero => 0 | succ k => k end",
         "def sub (n m : Nat) : Nat := match m with | zero => n | succ k => pred (sub n k) end",
         "def Fin (n : Nat) : U 0 := match n with | zero => Empty | succ k => Sum (Fin k) Unit end",
         "def total (n : Nat) : (Fin n -> Nat) -> Nat := match n return (k. (Fin k -> Nat) -> Nat) with",
         "  | zero => fun c => 0 | succ k => fun c => add (total k (fun x => c (inl x))) (c (inr tt)) end",
         "def fins (n : Nat) : Nat := total n (fun x => 1)",
         "def Slot (n : Nat) : U 0 := match n with | zero => Nat | succ k => Nat end",
         "def count (n : Nat) : (Slot n -> Nat) -> Nat := match n return (k. (Slot k -> Nat) -> Nat) with",
         "  | zero => fun c => 0 | succ k => fun c => add (count k (fun x => 1)) (c 0) end",
         "def slots (n : Nat) : Nat := count n (fun x => 1)",
         f"def same0 (n : Nat) : Nat := {base} n", f"def chain0 (n : Nat) : Nat := {base} n",
         f"def both0 (n m : Nat) : Nat := add m ({base} n)", f"def pair0 (n : Nat) : Nat * Nat := ({base} n, n)"]
    for i in range(n):
        s += [f"def same{i + 1} (n : Nat) : Nat := succ (same{i} n)",
              f"def chain{i + 1} (n : Nat) : Nat := chain{i} (succ n)",
              f"def both{i + 1} (n m : Nat) : Nat := both{i} (succ n) (succ m)",
              f"def pair{i + 1} (n : Nat) : Nat * Nat := (snd (pair{i} n), fst (pair{i} n))"]
    s += [f"def same (n : Nat) : Nat := same{n} n", f"def chain (n : Nat) : Nat := chain{n} n",
          f"def both (n : Nat) : Nat := both{n} n n", f"def pairs (n : Nat) : Nat := fst (pair{n} n)",
          f"def args (n : Nat) : Nat := {'dbl (' * n}{base} n{')' * n}",
          "def lets (n : Nat) : Nat := " + "".join(f"let x{i} := succ {f'x{i - 1}' if i else 'n'} in " for i in range(n)) + f"{base} x{n - 1}",
          "def twice (n : Nat) : Nat := " + "".join(f"let x{i} := sub {f'x{i - 1} x{i - 1}' if i else 'n n'} in " for i in range(n)) + f"{base} x{n - 1}"]
    return "\n".join(s + [f"def {e}At3 : Nat := {e} 3" for e in SHAPES]) + "\n"

ORDER = {"let n := bad 3 in fins n": "4", "let n := bad 2 in add (fins n) 5": "8", "fins (bad 3)": "4",
         "let n := bad 3 in add (fins n) n": None}  # None: must be refused

def value(shape, n):
    return {"same": 3 + n, "chain": 3 + n, "both": 2 * (3 + n), "pairs": 3, "args": 3 * 2 ** n, "lets": 3 + n, "twice": 0}[shape]

tmp = tempfile.mkdtemp()
print("| Program | " + " | ".join(f"{os.path.basename(p)}, {n}" for p in sys.argv[1:] for n in LEVELS) + " |")
for base, at in (("bad", ""), ("fins", ""), ("slots", ""), ("fins", "At3"), ("slots", "At3")):
    for shape in SHAPES:
        row = []
        for prog in sys.argv[1:]:
            for n in LEVELS:
                with open(f"{tmp}/Nested.fj", "w") as f: f.write(module(base, n))
                start = time.time()
                try:
                    r = subprocess.run([prog, "extract", f"{tmp}/Nested.fj", "--entry", f"Nested.{shape}{at}"] +
                                       (["--run", "[]"] if at else ["--output", f"{tmp}/o"]), capture_output=True, text=True, timeout=20)
                    if at: assert r.stdout.strip() == str(value(shape, n)), r
                    else: assert r.returncode == 1, r
                    row.append(f"{time.time() - start:.2f}")
                except subprocess.TimeoutExpired: row.append("over 20")
                except AssertionError: row.append("refused" if at and r.returncode == 1 else "WRONG")
        print(f"| `{base}`, `{shape}`, {'at 3' if at else 'refused'} | " + " | ".join(row) + " |", flush=True)
print("\n| Program | " + " | ".join(os.path.basename(p) for p in sys.argv[1:]) + " |")
for text, right in ORDER.items():
    with open(f"{tmp}/Nested.fj", "w") as f: f.write(module("bad", 1) + f"def order : Nat := {text}\n")
    row = []
    for prog in sys.argv[1:]:
        r = subprocess.run([prog, "extract", f"{tmp}/Nested.fj", "--entry", "Nested.order", "--run", "[]"], capture_output=True, text=True, timeout=20)
        row.append("refused" if r.returncode == 1 else r.stdout.strip() if r.stdout.strip() == right else "WRONG")
    print(f"| `{text}` | " + " | ".join(row) + " |")
