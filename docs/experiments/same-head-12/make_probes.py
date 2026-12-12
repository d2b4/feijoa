"""Writes the probe files (python3 make_probes.py <dir>). The committed probes/ directory is its output, plus N5.fj."""
import os, sys
D = sys.argv[1]
def w(name, src):
    open(os.path.join(D, name + ".fj"), "w").write(src)
def addIsU(m):
    return (f"module {m}\n"
            "def add (m n : Nat) : Nat := match m with | zero => n | succ k => succ (add k n) end\n"
            "def IsU (op : Nat -> Nat -> Nat) : U 0 := Pi (x : Nat) -> Path Nat (op zero x) x\n"
            "def opOf {op : Nat -> Nat -> Nat} (h : IsU op) : Nat -> Nat -> Nat := op\n")
w("ShA", addIsU("ShA") + "def natU : IsU add := fun x => <i> x\ndef useU {op : Nat -> Nat -> Nat} (h : IsU op) : IsU op := h\ndef t : IsU add := useU natU\ndef two : Nat := opOf natU (succ zero) (succ zero)\ntheorem w : two = succ (succ zero) := <i> succ (succ zero)\n")
w("ShAf", addIsU("ShAf") + "def natU : IsU add := fun x => <i> x\ndef two : Nat := opOf natU (succ zero) (succ zero)\ntheorem w : two = succ zero := <i> succ zero\n")
w("ShB", addIsU("ShB") + "def natU : ShB.IsU ShB.add := fun x => <i> x\ndef two : Nat := opOf natU (succ zero) (succ zero)\ntheorem w : two = succ (succ zero) := <i> succ (succ zero)\n")
w("ShCLib", addIsU("ShCLib"))
w("ShC", "module ShC\nimport ShCLib\ndef natU : ShCLib.IsU ShCLib.add := fun x => <i> x\ndef two : Nat := opOf natU (succ zero) (succ zero)\ntheorem w : two = succ (succ zero) := <i> succ (succ zero)\n")
def fallback(m, wit):
    return (f"module {m}\n"
            "def pred (n : Nat) : Nat := match n with | zero => zero | succ k => k end\n"
            "def Q2 (x y : Nat) : U 0 := Path Nat (match x with | zero => zero | succ k => k end) (pred y)\n"
            "def useQ2 {m : Nat} (h : Q2 m zero) (p : Path Nat m (succ zero)) : Nat := m\n"
            "def t (h0 : Q2 zero (succ zero)) (q : Path Nat (succ zero) (succ zero)) : Nat := useQ2 h0 q\n"
            f"theorem w (h0 : Q2 zero (succ zero)) (q : Path Nat (succ zero) (succ zero)) : t h0 q = {wit} := <i> {wit}\n")
w("ShD", fallback("ShD", "succ zero"))
w("ShDf", fallback("ShDf", "zero"))
w("ShE1", "module ShE1\ndef K (x : Nat) : U 0 := Nat\ndef useK {m : Nat} (h : K m) (p : Path Nat m (succ zero)) : Nat := m\ndef t (n : K zero) (q : Path Nat (succ zero) (succ zero)) : Nat := useK n q\ntheorem w (n : K zero) (q : Path Nat (succ zero) (succ zero)) : t n q = succ zero := <i> succ zero\n")
w("ShE2", "module ShE2\ndef mulZ (a b : Nat) : Nat := match a with | zero => zero | succ k => b end\ndef Q (x : Nat) : U 0 := Path Nat (mulZ zero x) zero\ndef useQ {m : Nat} (h : Q m) (p : Path Nat m (succ zero)) : Nat := m\ndef t (h : Q zero) (q : Path Nat (succ zero) (succ zero)) : Nat := useQ h q\ntheorem w (h : Q zero) (q : Path Nat (succ zero) (succ zero)) : t h q = succ zero := <i> succ zero\n")
w("ShF", "module ShF\ndef KL.{u} (x : Nat) : U 0 := Path Nat (match x with | zero => zero | succ k => k end) zero\ndef useKL {m : Nat} (h : KL.{0} m) (p : Path Nat m (succ zero)) : Nat := m\ndef t (n : KL.{1} zero) (q : Path Nat (succ zero) (succ zero)) : Nat := useKL n q\ntheorem w (n : KL.{1} zero) (q : Path Nat (succ zero) (succ zero)) : t n q = succ zero := <i> succ zero\n")
def noninj(m, call):
    return (f"module {m}\n"
            "def pred (n : Nat) : Nat := match n with | zero => zero | succ k => k end\n"
            "def P (n : Nat) : U 0 := Path Nat (pred n) zero\n"
            "def useP {m : Nat} (h : P m) (p : Path Nat m (succ zero)) : Nat := m\n"
            f"def t (h0 : P zero) (q : Path Nat (succ zero) (succ zero)) : Nat := {call}\n")
w("ShG1", noninj("ShG1", "useP h0 q"))
w("ShG2", noninj("ShG2", "@useP (succ zero) h0 q"))
w("ShG3", "module ShG3\ndef K (x : Nat) : U 0 := Nat\ndef useK {m : Nat} (h : K m) : Nat := m\ndef t (n : K zero) : Nat := useK n\n")
w("ShH", "module ShH\ndef add (m n : Nat) : Nat := match m with | zero => n | succ k => succ (add k n) end\ndef IsUL.{u} (op : Nat -> Nat -> Nat) : U 0 := Pi (x : Nat) -> Path Nat (op zero x) x\ndef natU : IsUL.{0} add := fun x => <i> x\ndef opOfL.{u} {op : Nat -> Nat -> Nat} (h : IsUL.{u} op) : Nat -> Nat -> Nat := op\ndef two : Nat := opOfL natU (succ zero) (succ zero)\ntheorem w : two = succ (succ zero) := <i> succ (succ zero)\n")
def nest(k, x, f="wrap"):
    return "(" + (f + " (") * k + x + ")" * k + ")"
w("ShI1", "module ShI1\ndef wrap (x : Nat) : Nat := succ x\ndef useK {f : Nat -> Nat} (q : Path Nat " + nest(30, "f zero") + " " + nest(30, "zero") + ") : Nat := zero\ndef t (q0 : Path Nat " + nest(30, "succ zero") + " " + nest(30, "zero") + ") : Nat := useK q0\n")
w("ShI2", "module ShI2\ndef wrap (x : Nat) : Nat := succ x\ntheorem t : Path Nat " + nest(30, "zero") + " " + nest(30, "zero") + " := <i> " + nest(30, "zero") + "\n")
w("ShI3", "module ShI3\ndef Box (A : U 0) : U 0 := cSigma (_ : A) * cNat 0\ntheorem t : Path (U 0) " + nest(30, "cNat 0", "Box") + " " + nest(30, "cNat 0", "Box") + " := <i> " + nest(30, "cNat 0", "Box") + "\n")
# New: the implicit is solved only by the same-head rule, and elaboration needs it before the end.
base = ("def notB (b : Bool) : Bool := match b with | true => false | false => true end\n"
        "def IsB (b : Bool) : U 0 := Path Bool (notB b) false\n"
        "def Ret (b : Bool) : U 0 := match b with | true => Nat -> Nat | false => Nat end\n"
        "def hT : IsB true := <i> false\n")
w("N1", "module N1\n" + base + "axiom mk {b : Bool} (h : IsB b) : Ret b\ndef t : Nat := mk hT zero\n")
w("N2", "module N2\n" + base + "def mk2 {b : Bool} (h : IsB b) (f : Ret b) : Nat := zero\ndef t : Nat := mk2 hT (fun x => x)\n")
# New: as ShG1, but the deciding argument comes first (the rule then never fires).
w("N3", noninj("N3", "useP h0 q").replace("def useP {m : Nat} (h : P m) (p : Path Nat m (succ zero))", "def useP {m : Nat} (p : Path Nat m (succ zero)) (h : P m)").replace("useP h0 q\n", "useP q h0\n"))
# New: ShG1 and a D12 case in one module (a whole-file fallback to no rule cannot accept both).
w("N4", noninj("N4", "useP h0 q").replace("module N4\n", "module N4\n" + addIsU("X").split("\n", 1)[1]) + "def natU : IsU add := fun x => <i> x\ndef two : Nat := opOf natU (succ zero) (succ zero)\n")
print("ok")
