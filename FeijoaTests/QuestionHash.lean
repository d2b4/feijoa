import Feijoa.Kernel.Conv.Stored

/-! # The hash of a question (`Feijoa.Kernel.Question.hash`)

The table of the comparison passes all questions with the same hash at each look-up (#677). So the hash has to read every
part of a question. Each list below changes one part in many ways, and no two hashes agree. -/

namespace FeijoaTests.QuestionHash

open Feijoa.Syntax Feijoa.Kernel

private def distinct (q : Nat → Question) : Bool :=
  let hs := ((List.range 500).map fun i => (q i).hash).mergeSort
  (hs.zip (hs.drop 1)).all fun (a, b) => a < b

private def lvl : Nat → Lvl
  | 0 => .zero
  | n + 1 => .succ (lvl n)

private def nat : Nat → Tm 2 1
  | 0 => .leaf .zero
  | n + 1 => .unOp .succ (nat n)

/-- A face that says the binary digits of `n`. -/
private def face : (digits n : Nat) → Cof 2
  | 0, _ => .ceq (.var 0) .zero
  | k + 1, n => .cand (.ceq (.var (if n % 2 = 0 then 0 else 1)) .one) (face k (n / 2))

private def path (n : Nat) : Ty 2 1 := .pathP (.leaf .nat) (nat n) (nat 0)
private def ctx (A : Ty 2 0) : Ctx 2 1 := .snoc .nil A
private def q (Φ : FaceCtx 2) (Γ : Ctx 2 1) (t : Tm 2 1) (A : Ty 2 1) : Question := .tm true Φ Γ t (.var 0) A

-- the type at which two terms are compared, and a level, the dimensions and the faces in them
#guard distinct fun i => q [] (ctx (.leaf .nat)) (nat 0) (path i)
#guard distinct fun i => q [] (ctx (.leaf .nat)) (nat 0) (.leaf (.u (lvl i)))
#guard distinct fun i => q [] (ctx (.leaf .nat)) (.const 0 [lvl i, .zero]) (.leaf .nat)
#guard distinct fun i => q [] (ctx (.leaf .nat)) (.split (face 9 i) (nat 0) .ctop (nat 1)) (.leaf .nat)
-- a type deep in the list of variables, and the faces that hold
#guard distinct fun i => q [] (ctx (.leaf (.u (lvl i)))) (nat 0) (.leaf .nat)
#guard distinct fun i => q [face 9 i] (ctx (.leaf .nat)) (nat 0) (.leaf .nat)
-- the kind of the question, and whether the arguments may be tried first
#guard ([Question.ty true [] (ctx (.leaf .nat)) (.el (nat 0)) (.el (nat 1)), .ty false [] (ctx (.leaf .nat)) (.el (nat 0)) (.el (nat 1)),
  .tm true [] (ctx (.leaf .nat)) (nat 0) (nat 1) (.leaf .nat), .tm false [] (ctx (.leaf .nat)) (nat 0) (nat 1) (.leaf .nat),
  .neut true [] (ctx (.leaf .nat)) (nat 0) (nat 1), .neut false [] (ctx (.leaf .nat)) (nat 0) (nat 1)].map Question.hash).Nodup

end FeijoaTests.QuestionHash
