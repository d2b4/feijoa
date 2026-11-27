import Feijoa.Syntax.Dim
import Feijoa.Syntax.Cof
import Feijoa.Syntax.Lvl

/-!
# Fragment `F1`–`F5c` Core Abstract Syntax (`Feijoa.Syntax.Term`)

Well-scoped dual-indexed types `Ty d n` and terms `Tm d n` (`d` dimension
variables, `n` local term variables, `Nat`-indexed global declarations, and
declaration-scoped universe levels `Lvl`) matching `docs/design/rule-sheet.md`
§§1–7, together with global signatures `Sig` and local telescopes `Ctx`.
-/

namespace Feijoa.Syntax

/-- Resolved global declaration index into a global signature `Sig`. -/
abbrev DeclId := Nat

mutual
  /-- Well-scoped `F1`–`F5c` types with `d` dimension variables and `n` local term variables. -/
  inductive Ty : Nat → Nat → Type where
    | empty : Ty d n
    | unit : Ty d n
    | bool : Ty d n
    | nat : Ty d n
    | sum (A B : Ty d n) : Ty d n
    | pi (A : Ty d n) (B : Ty d (n + 1)) : Ty d n
    | sigma (A : Ty d n) (B : Ty d (n + 1)) : Ty d n
    | pathP (A : Ty (d + 1) n) (a0 a1 : Tm d n) : Ty d n
    | u (l : Lvl) : Ty d n
    | el (a : Tm d n) : Ty d n
    | glue (φ : Cof d) (T : Ty d n) (e : Tm d n) (B : Ty d n) : Ty d n
    | list (A : Ty d n) : Ty d n
    | s1 : Ty d n
    | susp (A : Ty d n) : Ty d n
    | trunc (A : Ty d n) : Ty d n
    | id (A : Ty d n) (a0 a1 : Tm d n) : Ty d n
    deriving DecidableEq, Repr

  /-- Well-scoped `F1`–`F5c` terms with `d` dimension variables and `n` local term variables. -/
  inductive Tm : Nat → Nat → Type where
    | var (x : Fin n) : Tm d n
    | const (c : DeclId) (ls : List Lvl := []) : Tm d n
    | emptyRec (C : Ty d (n + 1)) (t : Tm d n) : Tm d n
    | tt : Tm d n
    | true : Tm d n
    | false : Tm d n
    | boolRec (C : Ty d (n + 1)) (t u0 u1 : Tm d n) : Tm d n
    | zero : Tm d n
    | succ (t : Tm d n) : Tm d n
    /-- Decimal numeral `k` (`M10.0n`, `docs/design/numerals.md`): one node whatever its value,
        equal to `succ^k zero` by the rules `natLit_zero` and `natLit_succ`. -/
    | natLit (k : Nat) : Tm d n
    | natRec (C : Ty d (n + 1)) (z : Tm d n) (s : Tm d (n + 2)) (t : Tm d n) : Tm d n
    | inl (t : Tm d n) : Tm d n
    | inr (t : Tm d n) : Tm d n
    | sumRec (C : Ty d (n + 1)) (u v : Tm d (n + 1)) (t : Tm d n) : Tm d n
    | lam (A : Ty d n) (t : Tm d (n + 1)) : Tm d n
    | app (f u : Tm d n) : Tm d n
    | pair (t u : Tm d n) : Tm d n
    | fst (t : Tm d n) : Tm d n
    | snd (t : Tm d n) : Tm d n
    | plam (t : Tm (d + 1) n) : Tm d n
    | papp (p : Tm d n) (r : Dim d) : Tm d n
    | abort : Tm d n
    | split (φ : Cof d) (t : Tm d n) (ψ : Cof d) (u : Tm d n) : Tm d n
    | com (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n
    | fhcom (A : Ty d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n
    | ann (t : Tm d n) (A : Ty d n) : Tm d n
    | cEmpty (l : Lvl) : Tm d n
    | cUnit (l : Lvl) : Tm d n
    | cBool (l : Lvl) : Tm d n
    | cNat (l : Lvl) : Tm d n
    | cU (l j : Lvl) : Tm d n
    | cSum (a b : Tm d n) : Tm d n
    | cPi (a : Tm d n) (b : Tm d (n + 1)) : Tm d n
    | cSigma (a : Tm d n) (b : Tm d (n + 1)) : Tm d n
    | cPathP (a : Tm (d + 1) n) (a0 a1 : Tm d n) : Tm d n
    | cGlue (φ : Cof d) (t e b : Tm d n) : Tm d n
    | lift (a : Tm d n) : Tm d n
    | glueTm (φ : Cof d) (T : Ty d n) (e : Tm d n) (B : Ty d n) (t a : Tm d n) : Tm d n
    | unglue (φ : Cof d) (e : Tm d n) (B : Ty d n) (g : Tm d n) : Tm d n
    | nil : Tm d n
    | cons (h t : Tm d n) : Tm d n
    | listRec (C : Ty d (n + 1)) (z : Tm d n) (c : Tm d (n + 3)) (xs : Tm d n) : Tm d n
    | cList (a : Tm d n) : Tm d n
    | base : Tm d n
    | loop (r : Dim d) : Tm d n
    | s1Rec (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n) (x : Tm d n) : Tm d n
    | cS1 (l : Lvl) : Tm d n
    | north : Tm d n
    | south : Tm d n
    | merid (a : Tm d n) (r : Dim d) : Tm d n
    | suspRec (C : Ty d (n + 1)) (nTerm sTerm : Tm d n) (m : Tm (d + 1) (n + 1)) (x : Tm d n) : Tm d n
    | coeSusp (A : Ty (d + 1) n) (r r' : Dim d) (b : Tm d n) : Tm d n
    | cSusp (a : Tm d n) : Tm d n
    | inTrunc (a : Tm d n) : Tm d n
    | squash (x y : Tm d n) (r : Dim d) : Tm d n
    | truncRec (C : Ty d (n + 1)) (f : Tm d (n + 1)) (sq : Tm d n) (x : Tm d n) : Tm d n
    | coeTrunc (A : Ty (d + 1) n) (r r' : Dim d) (b : Tm d n) : Tm d n
    | cTrunc (a : Tm d n) : Tm d n
    | idIn (φ : Cof d) (p : Tm d n) : Tm d n
    | idRec (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2)) (dTerm e : Tm d n) : Tm d n
    | coeId (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (b : Tm d n) : Tm d n
    | cId (a a0 a1 : Tm d n) : Tm d n
    deriving DecidableEq, Repr
end

/-- Whether `A` is a discrete/inductive/closed-HIT base type head (`Empty`, `Bool`, `Nat`, `Sum`, `List`, `S1`)
    where constant `com (_. A)` lowers directly to `fhcom A` via `com_fhcom` (ADR-09). -/
def Ty.isDiscreteHead {d n : Nat} : Ty d n → Bool
  | .empty | .bool | .nat | .sum _ _ | .list _ | .s1 => true
  | _ => false

/-- Whether `A` admits formal homogeneous composition `fhcom A` (`Empty`, `Bool`, `Nat`, `Sum`, `List`, `S1`, `Susp`, `Trunc`, `Id`).
    Parameterized HITs (`Susp`, `Trunc`) and Swan's `Id` have `hasFhcom = true` and `isDiscreteHead = false`
    so `com_susp`/`com_trunc`/`com_id` never collide with constant-line `com_fhcom` (`rule-sheet.md` §§5, 7). -/
def Ty.hasFhcom {d n : Nat} : Ty d n → Bool
  | .empty | .bool | .nat | .sum _ _ | .list _ | .s1 | .susp _ | .trunc _ | .id _ _ _ => true
  | _ => false

/-- Whether the outer type skeleton of `A` lies strictly within Fragment `F2`/`List`/`Id`
    (no `U l`, `El`, `Glue`, `S1`, `Susp`, or `Trunc` type constructors), ensuring dimension-invariant type erasure. -/
def Ty.isF2Skeleton {d n : Nat} : Ty d n → Bool
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .id _ _ _ => true
  | .sum A B | .pi A B | .sigma A B => A.isF2Skeleton && B.isF2Skeleton
  | .list A => A.isF2Skeleton
  | .u _ | .el _ | .glue _ _ _ _ | .s1 | .susp _ | .trunc _ => false

/-! ## Global Signatures (`Sig`) -/

/-- Transparency and assumption kind of a global declaration (`rule-sheet.md` §1.1). -/
inductive DeclKind where
  | defDecl (body : Tm 0 0)
  | opaqueDecl (body : Tm 0 0)
  | axiomDecl
  deriving DecidableEq, Repr

/-- A closed global declaration checked in empty `(Ψ = 0, Γ = 0)` with `levelParams` universe parameters. -/
structure Decl where
  ty : Ty 0 0
  kind : DeclKind
  levelParams : Nat := 0
  deriving DecidableEq, Repr

/-- Chronological snoc-list of global declarations.
    Appending `snoc S decl` assigns index `S.len` without shifting earlier `DeclId`s. -/
inductive Sig where
  | nil
  | snoc (S : Sig) (d : Decl)
  deriving DecidableEq, Repr

namespace Sig

/-- Number of declarations in `S`. -/
def len : Sig → Nat
  | .nil => 0
  | .snoc S _ => S.len + 1

/-- Look up declaration `c` in `S` (indices `0, …, S.len - 1`). -/
def lookup : Sig → DeclId → Option Decl
  | .nil, _ => none
  | .snoc S d, c => if c = S.len then some d else S.lookup c

theorem lookup_lt : ∀ {S : Sig} {c : DeclId} {d : Decl},
    S.lookup c = some d → c < S.len
  | .nil, _, _, h => nomatch h
  | .snoc S d', c, d, h => by
      unfold lookup at h
      split at h
      · next heq => subst heq; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (lookup_lt h)

theorem lookup_snoc_eq (S : Sig) (d : Decl) :
    (S.snoc d).lookup S.len = some d := by
  simp [lookup]

theorem lookup_snoc_of_ne {S : Sig} {d : Decl} {c : DeclId} (hne : c ≠ S.len) :
    (S.snoc d).lookup c = S.lookup c := by
  simp [lookup, hne]

theorem lookup_snoc_of_some {S : Sig} {d d' : Decl} {c : DeclId}
    (h : S.lookup c = some d) : (S.snoc d').lookup c = some d := by
  have hlt := lookup_lt h
  rw [lookup_snoc_of_ne (Nat.ne_of_lt hlt), h]

theorem lookup_none_of_ge : ∀ {S : Sig} {c : DeclId},
    S.len ≤ c → S.lookup c = none
  | .nil, _, _ => rfl
  | .snoc S _, _, hle => by
      simp only [len] at hle
      rw [lookup_snoc_of_ne (Nat.ne_of_gt (Nat.lt_of_succ_le hle))]
      exact lookup_none_of_ge (Nat.le_of_succ_le hle)

end Sig

/-! ## Local Term Contexts (`Ctx`) -/

/-- Well-scoped local dependent telescope `Γ` of `n` variables in dimension scope `d`.
    `x = 0` is the innermost (most recently bound) variable. -/
inductive Ctx (d : Nat) : Nat → Type where
  | nil : Ctx d 0
  | snoc {n : Nat} (Γ : Ctx d n) (A : Ty d n) : Ctx d (n + 1)
  deriving DecidableEq, Repr

end Feijoa.Syntax
