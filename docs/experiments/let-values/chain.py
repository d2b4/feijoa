"""Print a Feijoa file with a chain of values, each used twice by the next, that a type depends on.

    python3 chain.py K let        K `let`s, whose values the kernel does not need (issue 680)
    python3 chain.py K let-need   the same, where the last value has to be unfolded once
    python3 chain.py K def        `let-need` with each value as a definition of its own

docs/design/let-values.md has the times.
"""
import sys

k, mode = int(sys.argv[1]), sys.argv[2]
print("module T")
if mode == "def":
    print("def x0 (op : Nat -> Nat -> Nat) (x : Nat) : Nat := x")
    for i in range(1, k + 1):
        print(f"def x{i} (op : Nat -> Nat -> Nat) (x : Nat) : Nat := op (x{i - 1} op x) (x{i - 1} op x)")
    print("def f (op : Nat -> Nat -> Nat) (x : Nat) : Nat * Nat :=")
    a, b = f"(x{k} op x)", f"(x{k - 1} op x)"
elif mode in ("let", "let-need"):
    print("def f (op : Nat -> Nat -> Nat) (x0 : Nat) : Nat * Nat :=")
    for i in range(1, k + 1):
        print(f"  let x{i} : Nat := op x{i - 1} x{i - 1} in")
    a, b = f"x{k}", f"x{k - 1}"
else:
    sys.exit(__doc__)
right = a if mode == "let" else f"(op {b} {b})"
print(f"  ((fun (p : Path Nat {a} {right}) => (zero, zero)) (<i> {a}))")
