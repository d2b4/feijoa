import Feijoa.Extract.Counting.CheckDefs

/-!
# The text of a generated counting function (ADR-33)

`ExtractedProg.stepsModule` writes the definitions of `ExtractedProg.stepTerm` as a module of Feijoa. Nothing
is proved about the text. The module is checked like any other, and `ExtractedProg.checkSteps` compares its
definitions with the ones that they should be.

Each function puts its pieces in front of `k`, so that the time is in proportion to their number
(`Feijoa.Cost.CountingPrint`).
-/

namespace Feijoa.Extract

/-- A piece of the text. -/
inductive Piece where
  | text (s : String)
  | num (n : Nat)
  /-- The variable that is bound at depth `n`. -/
  | var (n : Nat)
  /-- The definition with the number `i`. -/
  | name (i : Nat)
  /-- A line break, and the spaces before the next line. -/
  | newLine (indent : Nat)

instance : Coe String Piece := ⟨.text⟩

/-- A type, in parentheses unless it is one word. -/
def IRTy.show : IRTy → List Piece → List Piece
  | .unit, k => "Unit" :: k
  | .bool, k => "Bool" :: k
  | .nat, k => "Nat" :: k
  | .pair A B, k => "(" :: A.show (" * " :: B.show (")" :: k))
  | .sum A B, k => "(Sum " :: A.show (" " :: B.show (")" :: k))
  | .list A, k => "(List " :: A.show (")" :: k)
  | .arr A B, k => "(" :: A.show (" -> " :: B.show (")" :: k))

/-- A type that stands between marks of its own. -/
def IRTy.showTop : IRTy → List Piece → List Piece
  | .pair A B, k => A.show (" * " :: B.show k)
  | .sum A B, k => "Sum " :: A.show (" " :: B.show k)
  | .list A, k => "List " :: A.show k
  | .arr A B, k => A.show (" -> " :: B.show k)
  | A, k => A.show k

def NatOp.libName : NatOp → String
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .div => "nat_div"
  | .mod => "nat_mod"
  | .pow => "nat_pow"

/-- Where a function of `lib/` is: its module and its name. -/
def StepLib.libName {A : IRTy} : StepLib A → List String × String
  | .op o => (["Foundations", "Naturals"], o.libName)
  | .divMod => (["Foundations", "Naturals"], "nat_div_mod")
  | .powRun => (["Programs", "Steps"], "pow_run")
  | .tick _ => (["Programs", "Steps"], "tick")
  | .bnd _ _ => (["Programs", "Steps"], "bnd")
  | .resume _ => (["Programs", "Steps"], "resume")
  | .stopTwice _ => (["Programs", "Steps"], "stop_twice")
  | .stopFold _ => (["Programs", "Steps"], "stop_fold")

/-- The text of a call's first word. A function that works for every type gets its types here: when they are left
    out, the elaborator looks for them again in each part of a long chain of calls (#603). -/
def StepLib.show {A : IRTy} : StepLib A → List Piece → List Piece
  | .tick A, k => "@tick " :: A.show k
  | .bnd A B, k => "@bnd " :: A.show (" " :: B.show k)
  | .resume A, k => "@resume " :: A.show k
  | .stopTwice A, k => "@stop_twice " :: A.show k
  | .stopFold A, k => "@stop_fold " :: A.show k
  | l, k => .text l.libName.2 :: k

/-- The text that `f` writes, in parentheses if `atom` is true. -/
def parens (atom : Bool) (f : List Piece → List Piece) (k : List Piece) : List Piece :=
  if atom then "(" :: f (")" :: k) else f k

/-- The text of an expression that is the first part of another: with its type `B` if the elaborator can't find
    it (`typed`). `f` writes the expression, and its first argument says whether to write one word or parentheses. -/
def withType (typed : Bool) (B : IRTy) (f : Bool → List Piece → List Piece) (k : List Piece) : List Piece :=
  if typed then "(" :: f false (" : " :: B.showTop (")" :: k)) else f true k

/-- The text of `e`. The variable `i` is bound at depth `n - 1 - i`. `atom` says that the text has to be one
    word or stand in parentheses. -/
def FjExpr.show (n indent : Nat) (atom : Bool) : {Γ : List IRTy} → {A : IRTy} →
    FjExpr Γ A → List Piece → List Piece
  | _, _, .var m, k => .var (n - 1 - m.idx) :: k
  | _, _, .lib l, k => parens atom l.show k
  | _, _, .named i _, k => .name i :: k
  | _, _, .unitLit, k => "tt" :: k
  | _, _, .bLit b, k => .text (if b then "true" else "false") :: k
  | _, _, .nLit i, k => .num i :: k
  | _, _, .succ e, k => parens atom (fun k => "succ " :: e.show n indent true k) k
  | _, _, .pair a b, k => "(" :: a.show n indent false (", " :: b.show n indent false (")" :: k))
  | _, _, .fst (A := A) (B := B) p, k =>
      parens atom (fun k => "fst " :: withType p.needsType (.pair A B) (fun atom k => p.show n indent atom k) k) k
  | _, _, .snd (A := A) (B := B) p, k =>
      parens atom (fun k => "snd " :: withType p.needsType (.pair A B) (fun atom k => p.show n indent atom k) k) k
  | _, .sum A B, .inl e, k => "(inl " :: e.show n indent true (" : " :: (IRTy.sum A B).showTop (")" :: k))
  | _, .sum A B, .inr e, k => "(inr " :: e.show n indent true (" : " :: (IRTy.sum A B).showTop (")" :: k))
  | _, .list A, .nil, k => "(nil : " :: (IRTy.list A).showTop (")" :: k)
  | _, _, .cons a b, k =>
      parens atom (fun k => "cons " :: a.show n indent true (" " :: b.show n indent true k)) k
  | _, .arr A _, .lam e, k =>
      "(fun (" :: .var n :: " : " :: A.showTop (") =>" :: .newLine indent ::
        e.show (n + 1) indent false (")" :: k))
  | _, _, .app (A := A) (B := B) f u, k =>
      parens atom (fun k => withType f.needsType (.arr A B) (fun _ k => f.show n indent false k)
        (" " :: u.show n indent true k)) k
  | _, A, .ite c t e, k =>
      parens atom (fun k => "boolRec (_. " :: A.showTop (") " :: c.show n (indent + 2) true
        (.newLine (indent + 2) :: t.show n (indent + 2) true
          (.newLine (indent + 2) :: e.show n (indent + 2) true k)))) k
  | _, A, .natRec z s i, k =>
      parens atom (fun k => "natRec (_. " :: A.showTop (")" ::
        .newLine (indent + 2) :: z.show n (indent + 2) true
          (.newLine (indent + 2) :: "(" :: .var n :: " " :: .var (n + 1) :: ". " ::
            s.show (n + 2) (indent + 2) false (")" ::
              .newLine (indent + 2) :: i.show n (indent + 2) true k)))) k
  | _, C, .sumRec u v s, k =>
      parens atom (fun k => "sumRec (_. " :: C.showTop (")" ::
        .newLine (indent + 2) :: "(" :: .var n :: ". " :: u.show (n + 1) (indent + 2) false (")" ::
          .newLine (indent + 2) :: "(" :: .var n :: ". " :: v.show (n + 1) (indent + 2) false (")" ::
            .newLine (indent + 2) :: s.show n (indent + 2) true k)))) k
  | _, B, .listRec (A := A) z f xs, k =>
      parens atom (fun k => "listRec (_. " :: B.showTop (")" ::
        .newLine (indent + 2) :: z.show n (indent + 2) true
          (.newLine (indent + 2) :: "(" :: .var n :: " " :: .var (n + 1) :: " " :: .var (n + 2) :: ". " ::
            f.show (n + 3) (indent + 2) false (")" ::
              .newLine (indent + 2) ::
                withType xs.needsType (.list A) (fun atom k => xs.show n indent atom k) k)))) k

/-- The text of a definition after its name, where `n` variables are bound. The outer functions are parameters. -/
def FjExpr.showDef (n : Nat) : {Γ : List IRTy} → {A : IRTy} → FjExpr Γ A → List Piece → List Piece
  | _, _, .lam (A := A) e, k => " (" :: .var n :: " : " :: A.showTop (")" :: e.showDef (n + 1) k)
  | _, A, e, k => " : " :: A.showTop (" :=" :: .newLine 2 :: e.show n 2 false k)

/-- The texts of the definitions in `needs`. -/
def showDefs : List StepNeed → List Piece
  | [] => []
  | .lib _ :: rest => showDefs rest
  | .named i e :: rest => "\ndef " :: .name i :: e.showDef 0 ("\n" :: showDefs rest)

/-- The text of a piece. The definitions are functions of the module of `root`, whose own number is `last`. A line
    starts with at most 60 spaces, so that the text of nested branches does not grow with the square of their
    depth. -/
def Piece.show (root : String) (last : Nat) : Piece → String
  | .text s => s
  | .num n => toString n
  | .var n => s!"x{n}"
  | .name i => if i = last then root else s!"{root}_loop{i + 1}"
  | .newLine indent => "\n" ++ "".pushn ' ' (min indent 60)

/-- **The module that counts `p`.** Its functions are `root` and one for each loop. -/
def ExtractedProg.stepsModule (p : ExtractedProg) (modName : String) (imports : List String) (entry root : String) :
    String :=
  let t := p.stepTerm
  String.join <|
    "module " :: modName :: "\n\n" ::
    imports.foldr (fun i k => "import " :: i :: "\n" :: k) (
    "\n-- The steps of `" :: entry :: "` and its result. `feijoa extract --steps-module` wrote this file: do not edit it.\n" ::
    (showDefs ((FjExpr.named (Γ := []) t.2 t.1).needs [])).map (Piece.show root t.2))

end Feijoa.Extract
