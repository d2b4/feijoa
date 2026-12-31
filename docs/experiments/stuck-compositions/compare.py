#!/usr/bin/env python3
"""Check generated equalities with two builds of Feijoa, and report where they answer differently.

Usage: compare.py BEFORE AFTER COUNT SEED DIRECTORY

Each program asks whether two terms with the dimensions `k` and `j` are equal. Both are written from one random
tree of compositions, coercions, matches and calls, and each of them puts functions that return their argument at
random places, so four in five programs hold a true equality. One in five compares two different trees. Some
compositions have a side on `k = 0 \\/ k = 1`. That side can be a `split`, or a composition on a face of the other
dimension whose side has a `split` in a `split`. The programs go into DIRECTORY, and those that both builds accept
are deleted. Exit status 1 if some answers differ.
"""

import collections
import concurrent.futures
import os
import random
import re
import subprocess
import sys

TYPES = {"Bool": "Bool", "Nat": "Nat", "Sum": "Sum A A", "List": "List A"}
VARIABLES = {"Bool": "bc", "Nat": "nm", "Sum": "sw", "List": "lo"}
VALUES = {"Bool": ["true", "false"], "Nat": ["0", "1"], "Sum": ["inl a", "inr a"], "List": ["nil", "cons a nil"]}
CASES = {"Bool": ("true", "false"), "Sum": ("inl _", "inr _"), "Nat": ("zero", "succ _")}


def header():
    out = "axiom A : U 0\naxiom a : A\n"
    out += "def not (b : Bool) : Bool := match b with | true => false | false => true end\n"
    out += "def swap (x : Sum A A) : Sum A A := match x with | inl y => inr y | inr z => inl z end\n"
    for name, ty in TYPES.items():
        out += f"axiom f{name} : ({ty}) -> {ty}\ndef i{name} (x : {ty}) : {ty} := x\n"
        for scrutinee, (first, second) in CASES.items():
            out += (f"def m{scrutinee}{name} (z : {TYPES[scrutinee]}) (p q : {ty}) : {ty} := "
                    f"match z with | {first} => p | {second} => q end\n")
    return out


def tree(rng, ty, depth):
    """A random term of type `ty`, as (kind, type, face, name of a dimension, parts)."""
    if depth == 0:
        return ("variable", ty, None, rng.choice(list(VARIABLES[ty]) + VALUES[ty]), [])
    kind = rng.choice(["coe", "com", "nested", "nested", "faces", "faces", "match", "call", "constructor"])
    if kind == "match":
        scrutinee = rng.choice(list(CASES))
        parts = [tree(rng, scrutinee, depth - 1)] + [tree(rng, ty, max(0, depth - 2)) for _ in range(2)]
        return (kind, ty, None, scrutinee, parts)
    return (kind, ty, (rng.choice("kj"), rng.choice("01")), f"i{depth}", [tree(rng, ty, depth - 1)])


def write(rng, term):
    kind, ty, face, name, parts = term
    line = f"(_. {TYPES[ty]})"

    def part(n=0):
        return write(rng, parts[n])

    if face:
        k, end = face
        j = "j" if k == "k" else "k"
    if kind == "variable":
        out = f"({name})"
    elif kind == "coe":
        out = f"coe {line} 0 1 ({part()})"
    elif kind == "com":
        out = f"com {line} 0 1 [{k} = {end} -> _. {part()}] ({part()})"
    elif kind == "nested":
        side = f"com {line} 0 {name} [{k} = 1 -> _. {part()}] ({part()})"
        cap = f"com {line} 0 0 [{k} = 1 -> _. {part()}] ({part()})"
        out = f"com {line} 0 1 [{k} = {end} -> {name}. {side}] ({cap})"
    elif kind == "faces":
        way = rng.choice(["plain", "split", "nested", "nested"])
        split = rng.random() < 0.7

        def side():
            if way == "plain":
                return part()
            if way == "split":
                return f"split [{k} = 0 -> {part()} | {k} = 1 -> {part()}]"
            inner = f"split [{k} = 0 /\\ {j} = {end} -> {part()} | {k} = 1 /\\ {j} = {end} -> {part()}]"
            if split:
                inner = f"split [{k} = 0 \\/ {j} = {end} -> {inner} | {k} = 1 -> {part()}]"
            return f"com {line} 0 1 [{j} = {end} -> _. {inner}] ({part()})"

        # Where the side can be stuck, the cap is the same composition without a `split`.
        cap = part()
        if way == "nested" and parts[0][3] not in VALUES[ty]:
            cap = f"com {line} 0 1 [{j} = {end} -> _. {cap}] ({part()})"
        out = f"com {line} 0 1 [{k} = 0 \\/ {k} = 1 -> _. {side()}] ({cap})"
    elif kind == "call":
        out = f"f{ty} ({part()})"
    elif kind == "constructor":
        out = {"Bool": "not", "Nat": "succ", "Sum": "swap", "List": "cons a"}[ty] + f" ({part()})"
    else:
        out = f"m{name}{ty} ({part(0)}) ({part(1)}) ({part(2)})"
    return f"i{ty} ({out})" if rng.random() < 0.35 else out


def program(seed, number):
    rng = random.Random(seed * 1000000 + number)
    ty = rng.choice(list(TYPES))
    term = tree(rng, ty, rng.choice([1, 2, 3]))
    other = tree(rng, ty, 2) if rng.random() < 0.2 else term
    left, right = write(rng, term), write(rng, other)

    def at(**ends):
        out = left
        for name, end in ends.items():
            out = re.sub(rf"\b{name}\b", end, out)
        return out

    square = f"PathP (k. Path ({TYPES[ty]}) ({at(j='0')}) ({at(j='1')})) (<j> {at(k='0')}) (<j> {at(k='1')})"
    return (f"module G{number}\n{header()}"
            "theorem t (b c : Bool) (n m : Nat) (s w : Sum A A) (l o : List A) :\n"
            f"  Path ({square}) (<k> <j> {left}) (<k> <j> {right}) := <_> <k> <j> {left}\n")


def answer(feijoa, path):
    try:
        run = subprocess.run([feijoa, "check", path], capture_output=True, text=True, timeout=10)
    except subprocess.TimeoutExpired:
        return "no answer in 10 s"
    if run.returncode == 0:
        return "accepted"
    code = re.search(r"error\[(\S+?)\]", run.stdout + run.stderr)
    return code[1] if code else f"exit status {run.returncode}"


def main():
    before, after, count, seed, directory = sys.argv[1:]

    def both(number):
        path = os.path.join(directory, f"G{number}.fj")
        with open(path, "w", encoding="utf-8") as out:
            out.write(program(int(seed), number))
        answers = answer(before, path), answer(after, path)
        if answers == ("accepted", "accepted"):
            os.remove(path)
        return number, answers

    totals = collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        for number, answers in pool.map(both, range(int(count))):
            totals[answers] += 1
            if answers[0] != answers[1]:
                print(f"G{number}.fj: {answers[0]} before, {answers[1]} after")
    for (one, two), n in totals.most_common():
        print(f"{n} programs: {one} before, {two} after")
    return any(one != two for one, two in totals)


if __name__ == "__main__":
    sys.exit(main())
