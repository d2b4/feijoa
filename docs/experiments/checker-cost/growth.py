#!/usr/bin/env python3
"""Time `feijoa check` on two families of correct files: python3 growth.py path/to/feijoa

lets: issue 673, `let`s of equal value. chains: issue 677, two chains of definitions with equal bodies."""
import pathlib, subprocess, sys, tempfile, time


def lets(k):
    body = "zero"
    for i in range(k, 0, -1):
        body = f"(add x{i} (add y{i} (add y{i} {body})))"
    names = "".join(f"  let x{i} := zero in\n  let y{i} := zero in\n" for i in range(1, k + 1))
    return f"module T\ndef add (a b : Nat) : Nat := succ b\ndef f : Nat :=\n{names}  {body}\n"


def chains(k):
    p = "(op : Nat -> Nat -> Nat) (z : Nat)"
    out = ["module T"]
    for n in "ab":
        out.append(f"def {n}0 {p} : Nat := z")
        out += [f"def {n}{i} {p} : Nat := op ({n}{i-1} op z) ({n}{i-1} op z)" for i in range(1, k + 1)]
    out.append(f"theorem t {p} : Path Nat (a{k} op z) (b{k} op z) := <i> a{k} op z")
    return "\n".join(out) + "\n"


with tempfile.TemporaryDirectory() as d:
    file = pathlib.Path(d) / "T.fj"
    for family, sizes in ((lets, (6, 7, 8, 9)), (chains, (14, 16, 18, 19))):
        for k in sizes:
            file.write_text(family(k))
            start = time.time()
            run = subprocess.run([sys.argv[1], "check", str(file)], capture_output=True, text=True)
            print(family.__name__, k, "accepted" if run.returncode == 0 else "refused", f"{time.time() - start:.2f} s", flush=True)
