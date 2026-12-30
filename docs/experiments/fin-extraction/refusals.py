"""How long an extractor takes to refuse a program with nested calls, for docs/design/finite-types-in-programs.md:
python3 refusals.py PROGRAM... It writes programs with 4, 8, 12 and 16 levels, in which the innermost function `bad`
cannot be extracted, and prints the seconds (`over 20`: stopped)."""
import subprocess, sys, tempfile, time

def module(n):
    s = ["module Nested",
         "def Dec (A : U 0) : U 0 := Sum A (A -> Empty)",
         "def sel (P : U 0) (d : Dec P) (m : Nat) : Nat := match d with | inl p => succ m | inr np => m end",
         "def yes (n : Nat) : Dec (Trunc Nat) := inl (inTrunc n)",
         "def bad (n : Nat) : Nat := sel (Trunc Nat) (yes n) n",
         "def add (n m : Nat) : Nat := match n with | zero => m | succ k => succ (add k m) end",
         "def dbl (n : Nat) : Nat := add n n",
         "def chain0 (n : Nat) : Nat := bad n", "def pair0 (n : Nat) : Nat * Nat := (bad n, n)"]
    for i in range(n):
        s += [f"def chain{i + 1} (n : Nat) : Nat := chain{i} (succ n)",
              f"def pair{i + 1} (n : Nat) : Nat * Nat := (snd (pair{i} n), fst (pair{i} n))"]
    return "\n".join(s + [f"def calls (n : Nat) : Nat := chain{n} n", f"def pairs (n : Nat) : Nat := fst (pair{n} n)",
                          f"def args (n : Nat) : Nat := {'dbl (' * n}bad n{')' * n}"]) + "\n"

tmp = tempfile.mkdtemp()
print("| Program, levels | " + " | ".join(sys.argv[1:]) + " |")
for entry in ("calls", "args", "pairs"):
    for n in (4, 8, 12, 16):
        with open(f"{tmp}/Nested.fj", "w") as f: f.write(module(n))
        row = []
        for prog in sys.argv[1:]:
            start = time.time()
            try:
                r = subprocess.run([prog, "extract", f"{tmp}/Nested.fj", "--entry", f"Nested.{entry}", "--output", f"{tmp}/o"],
                                   capture_output=True, timeout=20)
                assert r.returncode == 1, r
                row.append(f"{time.time() - start:.2f}")
            except subprocess.TimeoutExpired: row.append("over 20")
        print(f"| `{entry}`, {n} | " + " | ".join(row) + " |", flush=True)
