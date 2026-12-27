#!/usr/bin/env python3
"""Renaming-invariance (metamorphic) test for the default `feijoa check` pipeline.

Why this exists: the 2026-11-26 full-repository review found that a parameter named like a
binder the V2 elaborator generates (`_ih<depth>`) was silently captured, so an accepted file
computed and stated something different from its text. The existing adversarial tests were
written rule by rule and missed the rule without a freshness guard. This test checks the
property directly instead of the rules:

    Renaming a bound variable consistently never changes the verdict.

Each template carries a witness theorem that pins the *as-written* meaning, plus a twin with a
false witness. For every candidate name the true twin must be accepted (or refused with the
explicit `NAME_CAPTURE` diagnostic), and the false twin must never be accepted.

Usage: alpha_invariance.py <path-to-feijoa-binary> [--filter <label-substring>]
"""
import argparse
import json
import pathlib
import subprocess
import sys
import tempfile

# Names an author may legally write that collide with generated binders at some depth,
# plus ordinary controls. `X` is the renamed binder; `Y` is a second binder for templates
# that need two.
GENERATED = [f"{p}{d}" for p in ("_ih", "_m", "_w", "_q", "_v", "_d") for d in range(0, 7)]
CONTROLS = ["q", "ih", "r", "x", "acc", "_", "_0"]
NAMES = [n for n in GENERATED + CONTROLS if n != "_"]

TWO = "succ (succ zero)"

# Names of other binders in scope. Reusing one for an inner binder that the body never refers
# to by that name is ordinary shadowing and must not change the meaning either: this is how a
# zeta-expanded `let` right-hand side was captured (defect D5).
SHADOWING = ["a", "n", "s", "p", "f", "plainOther"]

ADD_SRC = "def add (m j : Nat) : Nat :=\n  match j with\n  | zero => m\n  | succ i => succ (add m i)\n  end\n\n"

# (label, source template, true witness, false witness[, candidate names for X])
# Instance arguments (#383): the renamed binder is the instance binder, which the search fills
# by its type, never by its name.
BOX_SRC = "structure Box (n : Nat) : U 0 where\n  box_val : Nat\nend\n\ndef get [B : Box zero] : Nat := B.box_val\n\n"

TEMPLATES = [
    ("instance-binder",
     BOX_SRC + "def f [X : Box zero] (n : Nat) : Nat := get\n",
     f"theorem w : f {{{{Box_mk ({TWO})}}}} zero = {TWO} := <i> {TWO}\n",
     "theorem w : f {{Box_mk (succ (succ zero))}} zero = zero := <i> zero\n"),
    # The body never names the inner binder, so renaming it onto the instance binder's name is
    # ordinary shadowing: the only match is then a shadowed hypothesis, refused with NAME_CAPTURE.
    ("instance-shadowed-by-inner-binder",
     BOX_SRC + "def f [B0 : Box zero] (n : Nat) : Nat := (fun (X : Nat) => get) n\n",
     f"theorem w : f {{{{Box_mk ({TWO})}}}} zero = {TWO} := <i> {TWO}\n",
     "theorem w : f {{Box_mk (succ (succ zero))}} zero = zero := <i> zero\n",
     NAMES + SHADOWING + ["B0"],
     {"B0"}),
    # Shadowed hypotheses are candidates like the others (review of #393). Two hypotheses whose
    # parents both fit, with `ishprop_box` in scope (rule 8): the search takes `B1.toBox`, and
    # renaming the unused inner binder onto `B1` is a capture, not a silent switch to `B0`.
    ("instance-two-hyps-shadowed",
     BOX_SRC + "axiom ishprop_box (p q : Box zero) : p = q\n\n"
     "structure Big : U 0 extends Box zero where\n  big_x : Nat\nend\n\n"
     "def f [B0 : Big] [B1 : Big] (n : Nat) : Nat := (fun (X : Nat) => get) n\n",
     f"theorem w : f {{{{Big_mk (Box_mk zero) zero}}}} {{{{Big_mk (Box_mk ({TWO})) zero}}}} zero = {TWO} := <i> {TWO}\n",
     f"theorem w : f {{{{Big_mk (Box_mk zero) zero}}}} {{{{Big_mk (Box_mk ({TWO})) zero}}}} zero = zero := <i> zero\n",
     NAMES + SHADOWING + ["B0", "B1"],
     {"B1"}),
    # A slot that unification, not the search, solves with a hypothesis a pattern binder shadows.
    ("instance-solved-shadowed",
     BOX_SRC + "def wit [B : Box zero] : get {{B}} = B.box_val := <i> B.box_val\n\n"
     "def u [B0 : Box zero] (n : Nat) : get {{B0}} = B0.box_val :=\n"
     "  match n with\n  | zero => wit\n  | succ X => wit\n  end\n",
     f"theorem w : get {{{{Box_mk ({TWO})}}}} = {TWO} := u {{{{Box_mk ({TWO})}}}} zero\n",
     f"theorem w : get {{{{Box_mk ({TWO})}}}} = zero := u {{{{Box_mk ({TWO})}}}} zero\n",
     NAMES + SHADOWING + ["B0"],
     {"B0"}),
    # A slot that fails only because a later slot was captured (review of #393): the capture is
    # reported, not the earlier slot's `INSTANCE_AMBIGUOUS`.
    ("instance-capture-reported-first",
     "structure Box (n : Nat) : U 0 where\n  box_p : n = n\nend\n\n"
     "structure Tag (n : Nat) : U 0 where\n  tag_n : Nat;\n  tag_p : n = n\nend\n\n"
     "def both {n : Nat} [B : Box n] [T : Tag n] : Nat := succ (succ n)\n\n"
     "def f [P : Box zero] [Q : Box (succ zero)] [B0 : Tag zero] (m : Nat) : Nat := (fun (X : Nat) => both) m\n",
     f"theorem w : f {{{{Box_mk (<i> zero)}}}} {{{{Box_mk (<i> succ zero)}}}} {{{{Tag_mk zero (<i> zero)}}}} zero = {TWO} := <i> {TWO}\n",
     "theorem w : f {{Box_mk (<i> zero)}} {{Box_mk (<i> succ zero)}} {{Tag_mk zero (<i> zero)}} zero = zero := <i> zero\n",
     NAMES + SHADOWING + ["B0"],
     {"B0"}),
    # Methods (#384): `box_val` is the projection whose receiver is an instance slot, filled by
    # the slot's type, never by the renamed binder's name.
    ("instance-method",
     BOX_SRC + "def f [X : Box zero] (n : Nat) : Nat := box_val\n",
     f"theorem w : f {{{{Box_mk ({TWO})}}}} zero = {TWO} := <i> {TWO}\n",
     "theorem w : f {{Box_mk (succ (succ zero))}} zero = zero := <i> zero\n"),
    ("instance-method-shadowed-by-inner-binder",
     BOX_SRC + "def f [B0 : Box zero] (n : Nat) : Nat := (fun (X : Nat) => box_val) n\n",
     f"theorem w : f {{{{Box_mk ({TWO})}}}} zero = {TWO} := <i> {TWO}\n",
     "theorem w : f {{Box_mk (succ (succ zero))}} zero = zero := <i> zero\n",
     NAMES + SHADOWING + ["B0"],
     {"B0"}),
    # Declared instances (#385): the slot falls to tier 3, `boxOfCrate` applied to the premise
    # `C0`; renaming the unused inner binder onto `C0` is a capture, as for a tier-1 fill.
    ("instance-declared-shadowed-by-inner-binder",
     BOX_SRC + "structure Crate (n : Nat) : U 0 where\n  crate_val : Nat;\n  crate_two : Nat\nend\n\n"
     "instance def boxOfCrate [K : Crate zero] : Box zero := Box_mk K.crate_val\n\n"
     "def f [C0 : Crate zero] (n : Nat) : Nat := (fun (X : Nat) => get) n\n",
     f"theorem w : f {{{{Crate_mk ({TWO}) zero}}}} zero = {TWO} := <i> {TWO}\n",
     "theorem w : f {{Crate_mk (succ (succ zero)) zero}} zero = zero := <i> zero\n",
     NAMES + SHADOWING + ["C0"],
     {"C0"}),
    # ...and the renamed binder is the instance's own premise, which the search fills by its type.
    ("instance-declared-premise",
     BOX_SRC + "structure Crate (n : Nat) : U 0 where\n  crate_val : Nat;\n  crate_two : Nat\nend\n\n"
     "instance def boxOfCrate [X : Crate zero] : Box zero := Box_mk X.crate_val\n\n"
     "def f [C0 : Crate zero] (n : Nat) : Nat := get\n",
     f"theorem w : f {{{{Crate_mk ({TWO}) zero}}}} zero = {TWO} := <i> {TWO}\n",
     "theorem w : f {{Crate_mk (succ (succ zero)) zero}} zero = zero := <i> zero\n"),
    ("instance-binder-rec",
     BOX_SRC + "def f [X : Box zero] (n : Nat) : Nat :=\n  match n with\n  | zero => get\n  | succ k => f k\n  end\n",
     f"theorem w : f {{{{Box_mk ({TWO})}}}} (succ zero) = {TWO} := <i> {TWO}\n",
     "theorem w : f {{Box_mk (succ (succ zero))}} (succ zero) = zero := <i> zero\n"),
    ("nat-match-nonrec",
     "def f (X : Nat) (n : Nat) : Nat :=\n  match n with\n  | zero => zero\n  | succ k => X\n  end\n",
     f"theorem w : f ({TWO}) (succ zero) = {TWO} := <i> {TWO}\n",
     "theorem w : f (succ (succ zero)) (succ zero) = zero := <i> zero\n"),
    ("nat-match-rec",
     "def f (X : Nat) (n : Nat) : Nat :=\n  match n with\n  | zero => X\n  | succ k => succ (f X k)\n  end\n",
     f"theorem w : f (succ zero) (succ zero) = {TWO} := <i> {TWO}\n",
     "theorem w : f (succ zero) (succ zero) = succ zero := <i> succ zero\n"),
    ("list-match-nonrec",
     "def f (X : Nat) (xs : List Nat) : Nat :=\n  match xs with\n  | nil => zero\n  | cons h t => X\n  end\n",
     f"theorem w : f ({TWO}) (cons zero nil) = {TWO} := <i> {TWO}\n",
     "theorem w : f (succ (succ zero)) (cons zero nil) = zero := <i> zero\n"),
    ("list-match-rec",
     "def f (X : Nat) (xs : List Nat) : Nat :=\n  match xs with\n  | nil => X\n  | cons h t => succ (f X t)\n  end\n",
     f"theorem w : f (succ zero) (cons zero nil) = {TWO} := <i> {TWO}\n",
     "theorem w : f (succ zero) (cons zero nil) = succ zero := <i> succ zero\n"),
    ("sum-match",
     "def f (X : Nat) (s : Sum Nat Nat) : Nat :=\n  match s with\n  | inl a => X\n  | inr b => b\n  end\n",
     f"theorem w : f ({TWO}) (inl zero) = {TWO} := <i> {TWO}\n",
     "theorem w : f (succ (succ zero)) (inl zero) = zero := <i> zero\n"),
    ("wildcard-lambda",
     "def f (X : Nat) : Nat -> Nat := fun _ => X\n",
     f"theorem w : f ({TWO}) zero = {TWO} := <i> {TWO}\n",
     "theorem w : f (succ (succ zero)) zero = zero := <i> zero\n"),
    ("nested-wildcards",
     "def f (X : Nat) : Nat -> Nat -> Nat := fun _ => fun _ => X\n",
     f"theorem w : f ({TWO}) zero zero = {TWO} := <i> {TWO}\n",
     "theorem w : f (succ (succ zero)) zero zero = zero := <i> zero\n"),
    ("let-zeta-under-lambda",
     "def f (X : Nat) : Nat -> Nat := let y := X in fun (b : Nat) => y\n",
     f"theorem w : f ({TWO}) zero = {TWO} := <i> {TWO}\n",
     "theorem w : f (succ (succ zero)) zero = zero := <i> zero\n"),
    ("let-then-match",
     "def f (X : Nat) (n : Nat) : Nat :=\n  let y := X in\n  match n with\n  | zero => zero\n  | succ k => y\n  end\n",
     f"theorem w : f ({TWO}) (succ zero) = {TWO} := <i> {TWO}\n",
     "theorem w : f (succ (succ zero)) (succ zero) = zero := <i> zero\n"),
    ("match-in-statement",
     "def g (X : Nat) (n : Nat) : Nat :=\n  match n with\n  | zero => X\n  | succ k => X\n  end\n",
     f"theorem w (n : Nat) : g ({TWO}) n = {TWO} :=\n  match n with\n  | zero => <i> {TWO}\n  | succ k => <i> {TWO}\n  end\n",
     "theorem w (X : Nat) (n : Nat) :\n    (match n with | zero => zero | succ k => X end) = zero :=\n"
     "  match n with\n  | zero => <i> zero\n  | succ k => w X k\n  end\n"),
    ("global-named-like-generated",
     "def X : Nat := succ (succ zero)\n\ndef f (n : Nat) : Nat :=\n  match n with\n  | zero => zero\n  | succ k => X\n  end\n",
     f"theorem w : f (succ zero) = {TWO} := <i> {TWO}\n",
     "theorem w : f (succ zero) = zero := <i> zero\n"),
    ("shadow-let-under-lambda",
     "def f (a : Nat) : Nat -> Nat := let y := a in fun (X : Nat) => y\n",
     f"theorem w : f ({TWO}) zero = {TWO} := <i> {TWO}\n",
     "theorem w : f (succ (succ zero)) zero = zero := <i> zero\n",
     SHADOWING + GENERATED),
    ("shadow-let-under-nat-pattern",
     "def f (a : Nat) (n : Nat) : Nat :=\n  let y := a in\n  match n with\n  | zero => zero\n  | succ X => y\n  end\n",
     f"theorem w : f ({TWO}) (succ zero) = {TWO} := <i> {TWO}\n",
     "theorem w : f (succ (succ zero)) (succ zero) = zero := <i> zero\n",
     SHADOWING + GENERATED),
    ("shadow-let-under-sum-pattern",
     "def f (a : Nat) (s : Sum Nat Nat) : Nat :=\n  let y := a in\n  match s with\n  | inl X => y\n  | inr c => c\n  end\n",
     f"theorem w : f ({TWO}) (inl zero) = {TWO} := <i> {TWO}\n",
     "theorem w : f (succ (succ zero)) (inl zero) = zero := <i> zero\n",
     SHADOWING + GENERATED),
    ("shadow-let-under-list-pattern",
     "def f (a : Nat) (xs : List Nat) : Nat :=\n  let y := a in\n  match xs with\n  | nil => zero\n  | cons X t => y\n  end\n",
     f"theorem w : f ({TWO}) (cons zero nil) = {TWO} := <i> {TWO}\n",
     "theorem w : f (succ (succ zero)) (cons zero nil) = zero := <i> zero\n",
     SHADOWING + GENERATED),
    ("transitive-shadow-let-under-lambda",
     "def f (a : Nat) : Nat :=\n  let x := a in let y := x in (fun (X : Nat) => let x := zero in fst (y, x)) zero\n",
     f"theorem w : f ({TWO}) = {TWO} := <i> {TWO}\n",
     "theorem w : f (succ (succ zero)) = zero := <i> zero\n",
     SHADOWING + GENERATED,
     {"a"}),
    ("let-inside-rec-nat",
     "def f (X : Nat) (n : Nat) : Nat :=\n  match n with\n  | zero => X\n  | succ k => let ih := f X k in succ ih\n  end\n",
     f"theorem w : f (succ zero) (succ zero) = {TWO} := <i> {TWO}\n",
     "theorem w : f (succ zero) (succ zero) = succ zero := <i> succ zero\n"),
    # Issue #38: in a recursive branch the scrutinee is the branch's constructor form (`n` is
    # `succ X`, `xs` is `cons h X`). Renaming the pattern binder must not change that, and an inner
    # binder named like it (`fun (X : Nat) => n` under `succ k`, with X = k) must be refused
    # (NAME_CAPTURE) rather than capture the `k` in `succ k`.
    ("nat-match-rec-scrutinee",
     ADD_SRC + "def f (n : Nat) : Nat :=\n  match n with\n  | zero => n\n  | succ X => add n (f X)\n  end\n",
     "theorem w : f 2 = 3 := <i> 3\n",
     "theorem w : f 2 = 4 := <i> 4\n"),
    ("nat-match-rec-scrutinee-inner-binder",
     ADD_SRC + "def f (n : Nat) : Nat :=\n  match n with\n  | zero => zero\n"
     "  | succ k => add ((fun (X : Nat) => n) zero) (f k)\n  end\n",
     "theorem w : f 2 = 3 := <i> 3\n",
     "theorem w : f 2 = 2 := <i> 2\n",
     NAMES + ["k"],
     {"k"}),
    ("list-match-rec-scrutinee",
     ADD_SRC + "def len (ys : List Nat) : Nat :=\n  match ys with\n  | nil => zero\n  | cons a b => succ (len b)\n  end\n\n"
     "def f (xs : List Nat) : Nat :=\n  match xs with\n  | nil => len xs\n  | cons h X => add (len xs) (f X)\n  end\n",
     "theorem w : f (cons zero (cons zero nil)) = 3 := <i> 3\n",
     "theorem w : f (cons zero (cons zero nil)) = 2 := <i> 2\n"),
    # Issue #35: top-level `let` bindings above a root recursive `match` (both zeta-expanded and
    # beta-shared). Renaming the `let` binder to `_ih*`/`_m*`/`_w*` must not change the verdict;
    # renaming it to `n` must fail explicitly with NAME_CAPTURE rather than silently miscompile.
    ("let-above-rec-nat-zeta",
     "def f (n : Nat) : Nat :=\n  let X := zero in\n  match n with\n  | zero => X\n  | succ k => f k\n  end\n",
     "theorem w : f 3 = 0 := <i> 0\n",
     "theorem w : f 3 = 1 := <i> 1\n",
     NAMES + ["n"],
     {"n"}),
    ("let-above-rec-nat-beta",
     ADD_SRC + "def f (n : Nat) : Nat :=\n  let X := succ zero in\n  match n with\n  | zero => X\n  | succ k => add X (f k)\n  end\n",
     "theorem w : f 2 = 3 := <i> 3\n",
     "theorem w : f 2 = 2 := <i> 2\n",
     NAMES + ["n"],
     {"n"}),
    # Issue #5 (`D15`): structurally recursive calls varying trailing explicit parameters.
    # Renaming the trailing accumulator across generated/plain names must not change the verdict;
    # renaming it to a pattern binder (`k`, `h`, `t`) must fail explicitly with NAME_CAPTURE.
    ("d15-nat-varying-acc",
     "def f (n X : Nat) : Nat :=\n  match n with\n  | zero => X\n  | succ k => f k (succ X)\n  end\n",
     "theorem w : f 3 4 = 7 := <i> 7\n",
     "theorem w : f 3 4 = 6 := <i> 6\n",
     NAMES + ["k"],
     {"k"}),
    ("d15-list-varying-acc",
     "def revAcc (xs X : List Nat) : List Nat :=\n  match xs with\n  | nil => X\n  | cons h t => revAcc t (cons h X)\n  end\n",
     "theorem w : revAcc (cons 1 (cons 2 nil)) nil = cons 2 (cons 1 nil) := <i> cons 2 (cons 1 nil)\n",
     "theorem w : revAcc (cons 1 (cons 2 nil)) nil = cons 1 (cons 2 nil) := <i> cons 1 (cons 2 nil)\n",
     NAMES + ["h", "t"],
     {"h", "t"}),
    # First-order approximation (M10.0u, defect D12): the implicit `X` is inferred from a hypothesis
    # at a concrete instance. `fun a b => b` also satisfies `IsU`, so the witness pins `add`.
    ("same-head-args",
     "def add (m n : Nat) : Nat :=\n  match m with\n  | zero => n\n  | succ k => succ (add k n)\n  end\n\n"
     "def IsU (op : Nat -> Nat -> Nat) : U 0 := Pi (x : Nat) -> Path Nat (op zero x) x\n\n"
     "def opOf {X : Nat -> Nat -> Nat} (h : IsU X) : Nat -> Nat -> Nat := X\n\n"
     "def natU : IsU add := fun X => <i> X\n\n"
     "def two : Nat := opOf natU (succ zero) (succ zero)\n",
     f"theorem w : two = {TWO} := <i> {TWO}\n",
     "theorem w : two = succ zero := <i> succ zero\n",
     NAMES + ["add", "op", "two", "natU", "opOf", "k", "m", "n"]),
    # The same rule's fallback: the unfoldings get stuck, the arguments disagree, and the stuck
    # constraint is kept until `q` fixes the implicit `X := succ zero`.
    ("same-head-fallback",
     "def pred (n : Nat) : Nat :=\n  match n with\n  | zero => zero\n  | succ k => k\n  end\n\n"
     "def Q2 (x y : Nat) : U 0 := Path Nat (match x with | zero => zero | succ k => k end) (pred y)\n\n"
     "def useQ2 {X : Nat} (h : Q2 X zero) (p : Path Nat X (succ zero)) : Nat := X\n\n"
     "def t (h0 : Q2 zero (succ zero)) (q : Path Nat (succ zero) (succ zero)) : Nat := useQ2 h0 q\n",
     "theorem w (h0 : Q2 zero (succ zero)) (q : Path Nat (succ zero) (succ zero)) : t h0 q = succ zero := <i> succ zero\n",
     "theorem w (h0 : Q2 zero (succ zero)) (q : Path Nat (succ zero) (succ zero)) : t h0 q = zero := <i> zero\n",
     NAMES + ["pred", "q", "h0", "t", "k", "x", "y"]),
    ("dimension-binder",
     "def f (p : Path Nat zero zero) : Path Nat zero zero := <X> p @ X\n",
     "theorem w (p : Path Nat zero zero) : f p = p := <j> p\n",
     "theorem w (p : Path Nat zero zero) : f p = (<k> succ zero) := <j> <k> succ zero\n"),
    # M10.2 (F6a Set Quotients): 2-binder `Quot`/`cQuot`, omitted-motive `quotRec _`, `coeQuot`,
    # and zeta-`let` shadowing under `Quot`, `quotRec`, and `coeQuot` binders.
    ("quot-rec-omitted-motive",
     "def Q : U 0 := Quot Nat (u v. Empty)\n"
     "def f (X : Nat) (sc : Q) : Q :=\n"
     "  quotRec _ (b. quotIn X)\n"
     "    (fun a0 a1 r => emptyRec _ r)\n"
     "    (fun x y p q2 cx cy cp cq => <i> <j> quotTrunc cx cy cp cq i j)\n"
     "    sc\n",
     f"theorem w : f ({TWO}) (quotIn zero) = quotIn ({TWO}) := <i> quotIn ({TWO})\n",
     "theorem w : f (succ (succ zero)) (quotIn zero) = quotIn zero := <i> quotIn zero\n",
     NAMES,
     {"r"}),
    ("shadow-let-under-quot",
     "def Q (a : Nat) : U 0 := let y := a in Quot Nat (b X. Path Nat b y)\n",
     "theorem w (a : Nat) : Path (Q a) (quotIn a) (quotIn zero) := <i> quotEq a zero (<j> a) i\n",
     "theorem w (a : Nat) : Path (Q a) (quotIn zero) (quotIn a) := <i> quotEq zero a (<j> a) i\n",
     SHADOWING + GENERATED,
     {"a"}),
    ("shadow-let-under-quot-rec",
     "def Q : U 0 := Quot Nat (u v. Empty)\n"
     "def f (a : Nat) (q : Q) : Q :=\n"
     "  let y := a in\n"
     "  quotRec (_. Q) (X. quotIn y)\n"
     "    (fun a0 a1 r => emptyRec _ r)\n"
     "    (fun x y2 p q2 cx cy cp cq => <i> <j> quotTrunc cx cy cp cq i j)\n"
     "    q\n",
     f"theorem w : f ({TWO}) (quotIn zero) = quotIn ({TWO}) := <i> quotIn ({TWO})\n",
     "theorem w : f (succ (succ zero)) (quotIn zero) = quotIn zero := <i> quotIn zero\n",
     SHADOWING + GENERATED,
     {"a"}),
    ("shadow-let-under-coe-quot",
     "def f (a : Nat) (q : Quot Nat (b c. Path Nat b a)) : Quot Nat (b c. Path Nat b a) :=\n"
     "  let y := a in coeQuot (i. Nat, (b X. Path Nat b y)) 0 0 q\n",
     f"theorem w : f ({TWO}) (quotIn ({TWO})) = quotIn ({TWO}) := <i> quotIn ({TWO})\n",
     f"theorem w : f ({TWO}) (quotIn ({TWO})) = quotIn zero := <i> quotIn zero\n",
     SHADOWING + GENERATED,
     {"a"}),
    # M10.3 (V2 Named Structures): `self` binder freshness, local shadowing of `S_field`,
    # inner binder in dependent structure field type, and zeta-`let` under `.field`.
    ("struct-param-named-self",
     "structure SelfS (X : Nat) : U 0 where\n"
     "  val : Nat;\n"
     "  eq : Path Nat X X\n"
     "end\n"
     "def mkS (n : Nat) : SelfS n := SelfS_mk n (<i> n)\n",
     f"theorem w : (mkS ({TWO})).val = ({TWO}) := <i> ({TWO})\n",
     f"theorem w : (mkS ({TWO})).val = zero := <i> zero\n",
     ["self", "_s0", "_s1", "_s2", "SelfS_mk", "SelfS_val", "n", "k"]),
    ("struct-proj-local-shadow",
     "structure PairS : U 0 where\n"
     "  a : Nat;\n"
     "  b : Nat\n"
     "end\n"
     "def getA (X : PairS -> Nat) (p : PairS) : Nat := p.a\n",
     f"theorem w : getA (fun _ => zero) (PairS_mk ({TWO}) zero) = ({TWO}) := <i> ({TWO})\n",
     f"theorem w : getA (fun _ => zero) (PairS_mk ({TWO}) zero) = zero := <i> zero\n",
     ["PairS_a", "PairS_b", "PairS_mk", "self", "_s0", "fn", "g"]),
    ("struct-dep-field-binder",
     "structure DepS : U 1 where\n"
     "  carrier : U 0;\n"
     "  fn : Pi (X : carrier) -> carrier\n"
     "end\n"
     "def natDep : DepS := DepS_mk Nat (fun z => succ z)\n",
     f"theorem w : natDep.fn (succ zero) = ({TWO}) := <i> ({TWO})\n",
     "theorem w : natDep.fn (succ zero) = zero := <i> zero\n",
     ["self", "_s0", "_s1", "DepS_carrier", "DepS_fn", "z", "u"]),
    ("struct-dep-field-shadow",
     "structure DepN : U 1 where\n"
     "  carrier : U 0;\n"
     "  fn : Pi (X : carrier) -> Nat\n"
     "end\n"
     "def natDepN : DepN := DepN_mk Nat (fun z => succ z)\n",
     f"theorem w : natDepN.fn (succ zero) = ({TWO}) := <i> ({TWO})\n",
     "theorem w : natDepN.fn (succ zero) = zero := <i> zero\n",
     ["carrier", "self", "_s0", "_s1", "DepN_carrier", "DepN_fn", "z", "u"]),
    ("shadow-let-under-proj",
     "structure BoxS : U 0 where\n"
     "  a : Nat\n"
     "end\n"
     "def f (a : BoxS) : BoxS -> Nat := let y := a in fun (X : BoxS) => y.a\n",
     f"theorem w : f (BoxS_mk ({TWO})) (BoxS_mk zero) = ({TWO}) := <i> ({TWO})\n",
     f"theorem w : f (BoxS_mk ({TWO})) (BoxS_mk zero) = zero := <i> zero\n",
     SHADOWING + GENERATED + ["BoxS_a", "self", "_s0"]),
    # M10.3s (V2 Sections): renaming a section `variable` and an explicitly `include`d hypothesis.
    ("section-var-rename",
     "section S\n"
     "  variable (X : Nat)\n"
     "  include X\n"
     "  def f : Nat := succ X\n"
     "end S\n",
     f"theorem w : f (succ zero) = ({TWO}) := <i> ({TWO})\n",
     "theorem w : f (succ zero) = zero := <i> zero\n"),
    ("section-include-rename",
     "section S\n"
     "  variable (a : Nat) (X : Path Nat a zero)\n"
     "  include X\n"
     "  def t : Path Nat a zero := X\n"
     "end S\n",
     "theorem w : t zero (<i> zero) = (<i> zero) := <j> <i> zero\n",
     f"theorem w : t zero (<i> zero) = (<i> ({TWO})) := <j> <i> zero\n",
     ["h", "p", "q", "_ih0", "_m0", "self", "z"]),
    # M10.4b (F6b Homotopy Pushouts): omitted-motive `pushoutRec _`, glue binders,
    # and zeta-`let` shadowing under `pushoutRec` and `coePushout` binders.
    ("pushout-rec-omitted-motive",
     "def c0 : Bool -> Nat := fun _ => zero\n"
     "def P : U 0 := Pushout Nat Nat Bool c0 c0\n"
     "def f (X : Nat) (sc : P) : Nat :=\n"
     "  pushoutRec _ (a. X) (b. X) (c i. X) sc\n",
     f"theorem w : f ({TWO}) (inlP zero) = ({TWO}) := <i> ({TWO})\n",
     f"theorem w : f ({TWO}) (inlP zero) = zero := <i> zero\n"),
    ("pushout-rec-glue-binder",
     "def c0 : Bool -> Unit := fun _ => tt\n"
     "def P : U 0 := Pushout Unit Unit Bool c0 c0\n"
     "def f (sc : P) : P :=\n"
     "  pushoutRec (_. P) (a. inlP a) (b. inrP b) (X j. glueP X j) sc\n",
     "theorem w : (<i> f (glueP true i)) = (<i> glueP true i) := <j> <i> glueP true i\n",
     "theorem w : (<i> f (glueP true i)) = (<i> inlP tt) := <j> <i> inlP tt\n"),
    ("shadow-let-under-pushout-rec-inl",
     "def c0 : Bool -> Nat := fun _ => zero\n"
     "def P : U 0 := Pushout Nat Nat Bool c0 c0\n"
     "def f (a : Nat) (sc : P) : Nat :=\n"
     "  let y := a in pushoutRec (_. Nat) (X. y) (b. y) (c i. y) sc\n",
     f"theorem w : f ({TWO}) (inlP zero) = ({TWO}) := <i> ({TWO})\n",
     f"theorem w : f ({TWO}) (inlP zero) = zero := <i> zero\n",
     SHADOWING + GENERATED,
     {"a"}),
    ("shadow-let-under-pushout-rec-glue",
     "def c0 : Bool -> Nat := fun _ => zero\n"
     "def P : U 0 := Pushout Nat Nat Bool c0 c0\n"
     "def f (a : Nat) (sc : P) : Nat :=\n"
     "  let y := a in pushoutRec (_. Nat) (a0. y) (b0. y) (X j. y) sc\n",
     f"theorem w : f ({TWO}) (inlP zero) = ({TWO}) := <i> ({TWO})\n",
     f"theorem w : f ({TWO}) (inlP zero) = zero := <i> zero\n",
     SHADOWING + GENERATED,
     {"a"}),
    ("shadow-let-under-coe-pushout",
     "def P : U 0 := Pushout Nat Nat Empty (fun e => emptyRec _ e) (fun e => emptyRec _ e)\n"
     "def f (p : Path (U 0) Nat Nat) (sc : P) :\n"
     "    PathP (i. Pushout (p @ i) (p @ i) Empty (fun e => emptyRec _ e) (fun e => emptyRec _ e))\n"
     "      sc (coePushout (j. El (p @ j), El (p @ j), Empty, fun e => emptyRec _ e, fun e => emptyRec _ e) 0 1 sc) :=\n"
     "  <i> let T := p @ i in\n"
     "    coePushout (X. El T, El T, Empty, fun e => emptyRec _ e, fun e => emptyRec _ e) 0 0\n"
     "      (coePushout (j. El (p @ j), El (p @ j), Empty, fun e => emptyRec _ e, fun e => emptyRec _ e) 0 i sc)\n",
     "theorem w : Path (Path P (inlP zero) (inlP zero)) (f (<i> Nat) (inlP zero)) (<i> inlP zero) := <j> <i> inlP zero\n",
     f"theorem w : Path (Path P (inlP zero) (inlP zero)) (f (<i> Nat) (inlP zero)) (<i> inlP ({TWO})) := <j> <i> inlP zero\n",
     ["i", "j", "k", "_d0", "_m0", "plainName"],
     {"i"}),

    # Phase 11.4: selective import disambiguation with local shadowing (`varQual` + `let` beta)
    ("p114_selective_import_shadow",
     "import ImpSelA (val)\nimport ImpSelB (other)\n"
     "def f (a : Nat) : Nat -> Nat := let y := val in fun (X : Nat) => y\n",
     "theorem w : Path Nat (f zero (succ zero)) (succ zero) := <i> succ zero\n",
     f"theorem w : Path Nat (f zero (succ zero)) ({TWO}) := <i> {TWO}\n",
     ["a", "y", "val", "other", "_m0", "plainName"]),

    # Phase 11.4: qualified aliased import with local binder named like the module alias or decl
    ("p114_qualified_alias_shadow",
     "import qualified ImpSelA as QA\n"
     "def f (X : Nat) : Nat := QA.val\n",
     "theorem w : Path Nat (f zero) (succ zero) := <i> succ zero\n",
     f"theorem w : Path Nat (f zero) ({TWO}) := <i> {TWO}\n",
     ["val", "QA", "x", "_m0", "plainName"]),

    # Issue #156: tactic-block (`by { ... }`) binder hygiene — compiler-generated and subgoal
    # branch binders must never collide with outer term, dimension, or global names.
    ("tac-cases-sum",
     "",
     "theorem w (X : Nat) (u : Sum Unit Unit) : X = X := by { cases u; rfl; rfl }\n",
     "theorem w (X : Nat) (u : Sum Unit Unit) : X = zero := by { cases u; rfl; rfl }\n",
     ["a", "b", "a0", "b0", "_m0", "_m2", "plainName"]),
    ("tac-induction-nat-ih",
     "",
     "theorem w (ih X : Nat) (n : Nat) : X = X := by { induction n; rfl; rfl }\n",
     "theorem w (ih X : Nat) (n : Nat) : X = zero := by { induction n; rfl; rfl }\n",
     ["ih0", "ih1", "ih2", "ih3", "_m0", "_m3", "plainName"]),
    ("tac-induction-list",
     "",
     "theorem w (X : Nat) (xs : List Unit) : X = X := by { induction xs; rfl; rfl }\n",
     "theorem w (X : Nat) (xs : List Unit) : X = zero := by { induction xs; rfl; rfl }\n",
     ["h", "h0", "ih", "ih0", "ih2", "_m2", "plainName"]),
    ("tac-cases-s1-dim",
     "",
     "theorem w (q : Path Nat zero (succ zero)) (u : S1) : Path Nat zero (succ zero) :=\n"
     "  <X> let v : Path Nat (q @ X) (q @ X) := by { cases u; rfl; rfl } in let v2 := v in q @ X\n",
     "theorem w (q : Path Nat zero (succ zero)) (u : S1) : Path Nat zero zero :=\n"
     "  <X> let v : Path Nat (q @ X) (q @ X) := by { cases u; rfl; rfl } in let v2 := v in q @ X\n",
     ["i", "i0", "j", "_d0", "_d1", "plainName"]),
    ("tac-cases-pushout",
     "def c0 : Bool -> Unit := fun _ => tt\n"
     "def P : U 0 := Pushout Unit Unit Bool c0 c0\n",
     "theorem w (X : Nat) (u : P) : X = X := by { cases u; rfl; rfl; rfl }\n",
     "theorem w (X : Nat) (u : P) : X = zero := by { cases u; rfl; rfl; rfl }\n",
     ["a", "b", "c", "i", "a0", "b0", "c0", "_m2", "plainName"]),
    ("tac-pathp-combinators-dim",
     "def s (n : Nat) : Nat := succ n\n",
     "theorem w (q : Path Nat zero (succ zero)) : Path Nat zero (succ zero) :=\n"
     "  <X> let v : Path Nat (s (q @ X)) (s (q @ X)) :=\n"
     "    by { sym; trans (s (q @ X)); ap s; rfl; rfl } in let v2 := v in q @ X\n",
     "theorem w (q : Path Nat zero (succ zero)) : Path Nat zero zero :=\n"
     "  <X> let v : Path Nat (s (q @ X)) (s (q @ X)) :=\n"
     "    by { sym; trans (s (q @ X)); ap s; rfl; rfl } in let v2 := v in q @ X\n",
     ["i", "j", "_d0", "_d1", "_d2", "plainName"]),
    ("tac-pathp-rewrite",
     "",
     "theorem w (X : Nat) (u v : Nat) (p : u = v) : Unit -> Path Nat X u -> Path Nat X v :=\n"
     "  by { intro _ h1; rewrite <- p; exact h1 }\n",
     "theorem w (X : Nat) (u v : Nat) (p : u = v) : Unit -> Path Nat X u -> Path Nat zero v :=\n"
     "  by { intro _ h1; rewrite <- p; exact h1 }\n",
     ["_rw", "_d0", "_d1", "_w0", "_w4", "i", "plainName"]),
    ("tac-pathp-rewrite-dim",
     "",
     "theorem w (q : Path Nat zero (succ zero)) (u v : Nat) (p : u = v) : Path Nat zero (succ zero) :=\n"
     "  <X> let d : Path Nat (q @ X) u -> Path Nat (q @ X) v := by { intro h1; rewrite <- p; exact h1 } in\n"
     "    let d2 := d in q @ X\n",
     "theorem w (q : Path Nat zero (succ zero)) (u v : Nat) (p : u = v) : Path Nat zero zero :=\n"
     "  <X> let d : Path Nat (q @ X) u -> Path Nat (q @ X) v := by { intro h1; rewrite <- p; exact h1 } in\n"
     "    let d2 := d in q @ X\n",
     ["_rw", "_d0", "_d1", "i", "plainName"]),
    ("tac-id-combinators-rewrite",
     "",
     "theorem w (X : Nat) (u v : Nat) (p : Id Nat u v) : Id Nat X u -> Id Nat X u :=\n"
     "  by { intro h1; rewrite p; rewrite <- p; sym; trans X; ap (fun (z : Nat) => z); sym; exact h1; rfl }\n",
     "theorem w (X : Nat) (u v : Nat) (p : Id Nat u v) : Id Nat X u -> Id Nat zero u :=\n"
     "  by { intro h1; rewrite p; rewrite <- p; sym; trans X; ap (fun (z : Nat) => z); sym; exact h1; rfl }\n",
     ["_y", "_p", "_y0", "_p0", "_y4", "_p4", "plainName"]),
    # Issue #252: a zeta-expanded `let` (used in a HIT boundary) whose RHS binds `<X> loop X`
    # must check identically when `X` is α-renamed to `i`, `j`, `k`, or any generated binder name.
    ("zeta-let-bound-dim",
     "def h : Path S1 base base :=\n"
     "  let l : Path S1 base base := <X> loop X in\n"
     "  let f : S1 -> S1 := fun (z : S1) =>\n"
     "    match z with\n"
     "    | base => l @ 0\n"
     "    | loop k => l @ k\n"
     "    end in\n"
     "  <i> f (l @ i)\n",
     "theorem w : h = (<i> loop i) := <j> <i> loop i\n",
     "theorem w : h = (<i> base) := <j> <i> base\n",
     NAMES + ["i", "j", "k"]),
]


def run(feijoa_bin: str, src: str, workdir: pathlib.Path):
    path = workdir / "A.fj"
    path.write_text("module A\n\n" + src)
    r = subprocess.run([feijoa_bin, "check", "--json", str(path)], capture_output=True, text=True)
    code = None
    if r.returncode != 0:
        try:
            code = json.loads(r.stderr.strip().splitlines()[-1]).get("code")
        except (ValueError, IndexError):
            code = "UNPARSEABLE_DIAGNOSTIC"
    return r.returncode, code


def main() -> int:
    parser = argparse.ArgumentParser(description="Renaming-invariance test for feijoa check.")
    parser.add_argument("feijoa_bin", help="Path to compiled feijoa binary")
    parser.add_argument("--filter", dest="label_filter", default=None,
                        help="Run only templates whose label contains this substring")
    args = parser.parse_args()
    selected = [
        t for t in TEMPLATES
        if args.label_filter is None or args.label_filter in t[0]
    ]
    if not selected:
        print(f"ERROR: --filter '{args.label_filter}' matched 0 templates", file=sys.stderr)
        return 2

    failures = []
    runs = 0
    refused = 0
    with tempfile.TemporaryDirectory() as tmp:
        work = pathlib.Path(tmp)
        (work / "ImpSelA.fj").write_text("module ImpSelA\ndef val : Nat := succ zero\n")
        (work / "ImpSelB.fj").write_text("module ImpSelB\ndef val : Nat := succ (succ zero)\ndef other : Nat := zero\n")
        for label, body, good, bad, *rest in selected:
            names = rest[0] if rest else NAMES
            expected_capture = rest[1] if len(rest) > 1 else set()
            base_good = run(args.feijoa_bin, (body + "\n" + good).replace("X", "plainName"), work)
            base_bad = run(args.feijoa_bin, (body + "\n" + bad).replace("X", "plainName"), work)
            if base_good != (0, None):
                failures.append(f"{label}: baseline true witness not accepted: {base_good}")
                continue
            if base_bad[0] == 0:
                failures.append(f"{label}: baseline false witness accepted")
                continue
            for name in names:
                rc, code = run(args.feijoa_bin, (body + "\n" + good).replace("X", name), work)
                runs += 1
                if name in expected_capture:
                    if rc == 1 and code == "NAME_CAPTURE":
                        refused += 1
                    else:
                        failures.append(
                            f"{label}: expected NAME_CAPTURE on intentional collision '{name}', "
                            f"got exit {rc} ({code})")
                elif rc == 0:
                    pass
                else:
                    failures.append(
                        f"{label}: renaming the binder to '{name}' changed the true witness "
                        f"verdict to exit {rc} ({code})")
                rc, code = run(args.feijoa_bin, (body + "\n" + bad).replace("X", name), work)
                runs += 1
                if rc == 0:
                    failures.append(
                        f"{label}: renaming the binder to '{name}' made a FALSE witness check")
    if failures:
        print("RENAMING-INVARIANCE TEST FAILED:", file=sys.stderr)
        for f in failures:
            print("  - " + f, file=sys.stderr)
        return 1
    print(f"  OK: {len(selected)} templates, {runs} checks, "
          f"{refused} explicit NAME_CAPTURE refusals, 0 verdict changes")
    return 0


if __name__ == "__main__":
    sys.exit(main())
