#!/usr/bin/env python3
"""Time `feijoa check` on programs that use a recursive result more than once.

    python3 measure.py OLD=/path/to/feijoa NEW=/path/to/other --sizes 20,200,1000,4000
    python3 measure.py OLD=... NEW=... --search LIB --sizes 0,11,15,20

The second form times a theorem about `finite_enumeration_repeats`, so LIB must be a copy of lib/ that
has Combinatorics/FiniteInjSurj.fj. Size 0 is the time for the imports alone. Prints processor time and
peak memory. A run is stopped after --limit seconds or at 9 GB.
"""
import argparse, concurrent.futures, pathlib, resource, subprocess, tempfile

XOR = """def nxor (a b : Bool) : Bool :=
  match a with
  | true => (match b with | true => false | false => true end)
  | false => b
  end
"""
APPEND = """def app (xs ys : List Nat) : List Nat := match xs with | nil => ys | cons h t => cons h (app t ys) end
"""
LISTS = """def rev (xs : List Nat) : List Nat := match xs with | nil => nil | cons h t => app (rev t) (cons h nil) end
def upto (n : Nat) : List Nat := match n with | zero => nil | succ k => cons k (upto k) end
def nth (xs : List Nat) (i : Nat) : Nat :=
  match xs with | nil => 0 | cons h t => (match i with | zero => h | succ j => nth t j end) end
def pred (n : Nat) : Nat := match n with | zero => 0 | succ k => k end
def sub (n m : Nat) : Nat := match m with | zero => n | succ k => pred (sub n k) end
def below (n m : Nat) : Bool := match sub n m with | zero => true | succ k => false end
def ins (x : Nat) (xs : List Nat) : List Nat :=
  match xs with
  | nil => cons x nil
  | cons h t => (match below x h with | true => cons x (cons h t) | false => cons h (ins x t) end)
  end
def sort (xs : List Nat) : List Nat := match xs with | nil => nil | cons h t => ins h (sort t) end
"""


def lets(n):
    return ("def pred (n : Nat) : Nat := match n with | zero => 0 | succ k => k end\n"
            "def sub (n m : Nat) : Nat := match m with | zero => n | succ k => pred (sub n k) end\n"
            "def isz (n : Nat) : Bool := match n with | zero => true | succ k => false end\n"
            "def tw (n : Nat) : Nat := let x0 := sub n n in "
            + "".join(f"let x{i} := sub x{i - 1} x{i - 1} in " for i in range(1, n)) + f"x{n - 1}\n")


EVEN = """def neg (b : Bool) : Bool := match b with | true => false | false => true end
def andb (a b : Bool) : Bool := match a with | true => b | false => false end
def add (a b : Nat) : Nat := match a with | zero => b | succ k => succ (add k b) end
def even (n : Nat) : Bool := match n with | zero => true | succ k => neg (even k) end
def count (n : Nat) (acc : Bool) : Bool :=
  match n with
  | zero => acc
  | succ k => (match acc with | true => count k false | false => count k true end)
  end
"""


def large(n):
    """A term of n parts that reads the variables k and x."""
    return "even (add k x)" if n == 1 else f"andb ({large(n // 2)}) ({large(n - n // 2)})"



PROGRAMS = {
    # The recursive result, a truth value, used twice.
    "twice": (XOR + "def f (n : Nat) : Bool := match n with | zero => true | succ k => nxor (f k) (f k) end\n",
              lambda n: f"Path Bool (f {n}) false := <i> false"),
    # The same through a function that uses its argument twice.
    "function": (XOR + "def dbl (a : Bool) : Bool := nxor a a\n"
                 "def f (n : Nat) : Bool := match n with | zero => true | succ k => dbl (f k) end\n",
                 lambda n: f"Path Bool (f {n}) false := <i> false"),
    # A pair whose parts are used several times.
    "pair": (XOR + "def f (n : Nat) : Sigma (_ : Bool) * Bool := match n with | zero => (true, false)"
             " | succ k => (snd (f k), nxor (fst (f k)) (snd (f k))) end\n",
             lambda n: f"Path Bool (fst (f {3 * (n // 3)})) true := <i> true"),
    # An accumulator that is used twice.
    "accumulator": (XOR + "def f (n : Nat) : Bool -> Bool := match n return (k. Bool -> Bool) with"
                    " | zero => fun a => a | succ k => fun a => f k (nxor a a) end\n",
                    lambda n: f"Path Bool (f {n} true) false := <i> false"),
    # n definitions, each of which uses the one before twice (issue #636).
    "definitions": (lambda n: XOR + "def b0 : Bool := nxor true true\n" + "".join(
                        f"def b{i} : Bool := nxor b{i - 1} b{i - 1}\n" for i in range(1, n)),
                    lambda n: f"Path Bool b{n - 1} false := <i> false"),
    # n `let`s, each used twice, looked at as a truth value and as a number (issue #636).
    "lets": (lambda n: lets(n), lambda n: "Path Bool (isz (tw 3)) true := <i> true"),
    "number lets": (lambda n: lets(n), lambda n: "Path Nat (tw 3) 0 := <i> 0"),
    # Nothing is used twice, and the comparison reads a list of length n: quadratic by its nature.
    "append": (APPEND + "def f (n : Nat) : List Nat := match n with | zero => nil | succ k => app (f k) (cons k nil) end\n"
               "def len (xs : List Nat) : Nat := match xs with | nil => 0 | cons h t => succ (len t) end\n",
               lambda n: f"Path Nat (len (f {n})) {n} := <i> {n}"),
    # Nothing is used twice: n steps.
    "parity": ("def neg (b : Bool) : Bool := match b with | true => false | false => true end\n"
               "def f (n : Nat) : Bool := match n with | zero => true | succ k => neg (f k) end\n",
               lambda n: f"Path Bool (f {2 * (n // 2)}) true := <i> true"),
    # Nothing is used twice: n steps with a function that carries a truth value.
    "carry": ("def f (n : Nat) : Bool -> Bool := match n return (k. Bool -> Bool) with | zero => fun a => a"
              " | succ k => fun a => f k (match a with | true => false | false => true end) end\n",
              lambda n: f"Path Bool (f {2 * (n // 2)} true) true := <i> true"),
    # A property for every number below n, which shares nothing: about n^2 steps. Watch the memory. The
    # second has sums where the first has truth values, so that the parts end in values with parts.
    "loop": ("def neg (b : Bool) : Bool := match b with | true => false | false => true end\n"
             "def even (n : Nat) : Bool := match n with | zero => true | succ k => neg (even k) end\n"
             "def same (a b : Bool) : Bool := match a with | true => b | false => neg b end\n"
             "def all (n : Nat) : Bool := match n with | zero => true"
             " | succ k => (match same (even k) (even k) with | true => all k | false => false end) end\n",
             lambda n: f"Path Bool (all {n}) true := <i> true"),
    "sum loop": ("def neg (s : Sum Bool Nat) : Sum Bool Nat := match s with | inl b => inr 1 | inr n => inl true end\n"
                 "def even (n : Nat) : Sum Bool Nat := match n with | zero => inl true | succ k => neg (even k) end\n"
                 "def same (a b : Sum Bool Nat) : Sum Bool Nat := match a with"
                 " | inl x => (match b with | inl y => inl true | inr m => inr 1 end)"
                 " | inr m => (match b with | inl y => inr 1 | inr k => inl true end) end\n"
                 "def all (n : Nat) : Bool := match n with | zero => true"
                 " | succ k => (match same (even k) (even k) with | inl x => all k | inr y => false end) end\n",
                 lambda n: f"Path Bool (all {n}) true := <i> true"),
    # Lists that are taken apart while they are made. Each rest of a list is an argument that gets a value
    # with parts. Watch the memory here too.
    "reverse": (APPEND + LISTS, lambda n: f"Path Nat (nth (rev (rev (upto {n}))) {n - 1}) 0 := <i> 0"),
    "sort": (APPEND + LISTS, lambda n: f"Path Nat (nth (sort (rev (upto {n}))) {n - 1}) {n - 1} := <i> {n - 1}"),
    # The reversed list is read to its end first, and then its sixth element. The checker asks for the value
    # of `nth xs`, which mentions the rest of the list as it was before it was evaluated.
    "read twice": (APPEND + LISTS + "def full (xs : List Nat) : List Nat :="
                   " match nth xs 1000000 with | zero => xs | succ k => nil end\n",
                   lambda n: f"Path Nat (nth (full (rev (rev (upto {n})))) 5) {n - 6} := <i> {n - 6}"),
    # Terms of n parts that are never evaluated. In the first, 2,000 steps with such a term wait for a loop
    # of 200,000 steps. In the second, the loop itself has the term in each step. They need --fuel 1000000.
    "large waiting": (lambda n: EVEN + "def g (n : Nat) (x : Nat) : Bool := match n with | zero => count 200000 true"
                      " | succ k => (match g k x with | true => true | false => " + large(n) + " end) end\n",
                      lambda n: "Path Bool (g 2000 3) true := <i> true"),
    "large loop": (lambda n: EVEN + "def f (n : Nat) (acc : Bool) (x : Nat) : Bool := match n with | zero => true"
                   " | succ k => (match acc with | true => f k true x | false => " + large(n) + " end) end\n",
                   lambda n: "Path Bool (f 200000 true 3) true := <i> true"),
    # These two show what bounds the depth. With the default --fuel they should end with OUT_OF_FUEL, and
    # not with an overflow of the stack. h n applies neg 2^n times, each to a result not computed yet.
    "nested": ("def neg (b : Bool) : Bool := match b with | true => false | false => true end\n"
               "def h (n : Nat) : Bool -> Bool := match n with | zero => fun x => neg x"
               " | succ k => fun x => h k (h k x) end\n",
               lambda n: f"Path Bool (h {n} true) true := <i> true"),
    # n definitions, each of which needs the one before at the bottom of a recursion 900 deep.
    "deep definitions": (lambda n: "def neg (b : Bool) : Bool := match b with | true => false | false => true end\n"
                         "def f (n : Nat) (x : Bool) : Bool := match n with | zero => x | succ k => neg (f k x) end\n"
                         "def a0 : Bool := true\n"
                         + "".join(f"def a{i} : Bool := f 900 a{i - 1}\n" for i in range(1, n + 1)),
                         lambda n: f"Path Bool a{n} true := <i> true"),
    # Two calls on different arguments: 2^n steps in any evaluator.
    "branch": ("def f (n : Nat) : Nat -> Bool := match n return (k. Nat -> Bool) with | zero => fun a => true"
               " | succ k => fun a => match f k (succ a) with | true => f k (succ (succ a)) | false => false end end\n",
               lambda n: f"Path Bool (f {n} 0) true := <i> true"),
}
SEARCH = """import Foundations.Naturals
import Hierarchy.Fin
import Hierarchy.FinSegments
import Hierarchy.FinNat
import Combinatorics.FiniteType
import Combinatorics.FiniteDecidable
import Combinatorics.FiniteInjSurj
def repeated_in (n : Nat) : Nat :=
  fst (@finite_enumeration_repeats.{0} (Fin (succ n)) finite_fin (fun k => @fin_nat n k))
"""


def limits():
    resource.setrlimit(resource.RLIMIT_DATA, (9 << 30, 9 << 30))


def run(program, name, size, fuel, limit, lib):
    with tempfile.TemporaryDirectory() as d:
        if lib:
            text = SEARCH + (f"theorem t : Path Nat (repeated_in {size - 1}) 0 := <i> 0\n" if size else "")
        else:
            source, claim = PROGRAMS[name]
            text = (source(size) if callable(source) else source) + f"theorem t : {claim(size)}\n"
        file = pathlib.Path(d, "T.fj")
        file.write_text("module T\n" + text)
        # `timeout` inside `time`: the other way round leaves the checker running.
        command = ["/usr/bin/time", "-f", "@%U %M", "timeout", str(limit), program, "check"]
        command += (["--root", lib] if lib else []) + (["--fuel", str(fuel)] if fuel else []) + [str(file)]
        done = subprocess.run(command, capture_output=True, text=True, preexec_fn=limits)
    output = done.stdout + done.stderr
    seconds, kilobytes = output[output.rindex("@") + 1:].split()[:2]
    if done.returncode == 124:
        return f"over {limit} s"
    answer = "accepted" if done.returncode == 0 else "OUT_OF_FUEL" if "OUT_OF_FUEL" in output else "refused or stopped"
    return f"{seconds} s, {int(kilobytes) // 1024} MB, {answer}"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("programs", nargs="+", metavar="LABEL=PATH")
    parser.add_argument("--sizes", default="20,200,1000,4000")
    parser.add_argument("--fuel", type=int, help="default: the program's own, 1024")
    parser.add_argument("--limit", type=int, default=8)
    parser.add_argument("--search", metavar="LIB")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--only", default=",".join(PROGRAMS), help="the programs to run, separated by commas")
    a = parser.parse_args()
    lib = str(pathlib.Path(a.search).resolve()) if a.search else None
    jobs = [(name, int(size), *p.split("=", 1)) for name in (["search"] if lib else a.only.split(","))
            for size in a.sizes.split(",") for p in a.programs]
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        results = pool.map(lambda j: run(j[3], j[0], j[1], a.fuel, a.limit, lib), jobs)
        for (name, size, label, _), result in zip(jobs, results):
            print(f"{name:13}{size:6}  {label:8}{result}", flush=True)


if __name__ == "__main__":
    main()
