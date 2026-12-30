import Feijoa.Extract.CoreIR
namespace Feijoa.Extract
/-- The type of a value in the counted program, as surface text. -/
def tyS : IRTy → String
  | .unit => "Unit" | .bool => "Bool" | .nat => "Nat"
  | .pair A B => s!"({tyS A} * {tyS B})" | .sum A B => s!"(Sum {tyS A} {tyS B})"
  | .list A => s!"(List {tyS A})" | .arr A B => s!"({tyS A} -> Nat * {tyS B})"

structure Q where
  binds : List (String × String)   -- calls and folds, in order: name, term of type `Nat * T`
  n : Nat                          -- steps that do not depend on the input
  v : String                       -- the value

abbrev QM := StateM Nat
def fresh (p : String) : QM String := modifyGet fun k => (s!"{p}{k}", k + 1)

def close (q : Q) : String :=
  let rec go : List (String × String) → String
    | [] => s!"(0, {q.v})"
    | [(r, e)] => if q.v == r then e else s!"(bnd {e} (fun {r} => (0, {q.v})))"
    | (r, e) :: bs => s!"(bnd {e} (fun {r} => {go bs}))"
  if q.n == 0 then go q.binds else if q.binds.isEmpty then s!"({q.n}, {q.v})" else s!"(tick {q.n} {go q.binds})"

def EnvS : List IRTy → Type | [] => Unit | _ :: Γ => String × EnvS Γ
def EnvS.get : {Γ : List IRTy} → {A : IRTy} → IRMem Γ A → EnvS Γ → String
  | _, _, .here, (s, _) => s | _, _, .there m, (_, ρ) => EnvS.get m ρ
def bindE (qs : List Q) (n : Nat) (e : String) (p := "r") : QM Q := do
  let r ← fresh p; return ⟨(qs.map (·.binds)).flatten ++ [(r, e)], n + (qs.map (·.n)).sum, r⟩
def pureE (qs : List Q) (v : String) : Q := ⟨(qs.map (·.binds)).flatten, 1 + (qs.map (·.n)).sum, v⟩
def opS : NatOp → String | .add => "add" | .sub => "sub" | .mul => "mul"

def IRExpr.q : {Γ : List IRTy} → {A : IRTy} → IRExpr Γ A → EnvS Γ → QM Q
  | _, _, .var m, ρ => return pureE [] (EnvS.get m ρ)
  | _, _, .unitLit, _ => return pureE [] "tt"
  | _, _, .bLit b, _ => return pureE [] (toString b)
  | _, _, .nLit n, _ => return pureE [] (toString n)
  | _, _, .succ e, ρ => do let a ← e.q ρ; return pureE [a] s!"(succ {a.v})"
  | _, _, .natOp o a b, ρ => do let a ← a.q ρ; let b ← b.q ρ; return pureE [a, b] s!"({opS o} {a.v} {b.v})"
  | _, A, .ite c t e, ρ => do
      let c ← c.q ρ; let t ← t.q ρ; let e ← e.q ρ
      bindE [c] 1 s!"(boolRec (_. Nat * {tyS A}) {c.v} {close t} {close e})"
  | _, A, .natCase z s n, ρ => do
      let n ← n.q ρ; let z ← z.q ρ; let k ← fresh "k"; let s ← s.q (k, ρ)
      bindE [n] 1 s!"(natRec (_. Nat * {tyS A}) {close z} ({k} {k}h. {close s}) {n.v})"
  | _, A, .natFold z s n, ρ => do
      let z ← z.q ρ; let n ← n.q ρ; let k ← fresh "k"; let ih ← fresh "ih"; let s ← s.q (ih, k, ρ)
      bindE [z, n] 1 s!"(natRec (_. Nat * {tyS A}) (0, {z.v}) ({k} {k}h. tick 1 (bnd {k}h (fun {ih} => {close s}))) {n.v})"
  | _, .arr A B, .natFoldFun z s n, ρ => do
      let z ← z.q ρ; let n ← n.q ρ; let k ← fresh "k"; let ih ← fresh "ih"; let a ← fresh "a"
      let s ← s.q (a, ih, k, ρ)
      return pureE [z, n] s!"(natRec (_. {tyS (.arr A B)}) {z.v} ({k} {ih}. fun ({a} : {tyS A}) => tick 1 {close s}) {n.v})"
  | _, _, .pair a b, ρ => do let a ← a.q ρ; let b ← b.q ρ; return pureE [a, b] s!"({a.v}, {b.v})"
  | _, _, .fst p, ρ => do let p ← p.q ρ; return pureE [p] s!"(fst {p.v})"
  | _, _, .snd p, ρ => do let p ← p.q ρ; return pureE [p] s!"(snd {p.v})"
  | _, .sum A B, .inl a, ρ => do let a ← a.q ρ; return pureE [a] s!"((inl {a.v}) : {tyS (.sum A B)})"
  | _, .sum A B, .inr a, ρ => do let a ← a.q ρ; return pureE [a] s!"((inr {a.v}) : {tyS (.sum A B)})"
  | _, A, .sumCase u v s, ρ => do
      let s ← s.q ρ; let x ← fresh "x"; let y ← fresh "y"; let u ← u.q (x, ρ); let v ← v.q (y, ρ)
      bindE [s] 1 s!"(sumRec (_. Nat * {tyS A}) ({x}. {close u}) ({y}. {close v}) {s.v})"
  | _, .list A, .nil, _ => return pureE [] s!"(nil : List {tyS A})"
  | _, _, .cons h t, ρ => do let a ← h.q ρ; let b ← t.q ρ; return pureE [a, b] s!"(cons {a.v} {b.v})"
  | _, B, .listCase z c xs, ρ => do
      let xs ← xs.q ρ; let z ← z.q ρ; let h ← fresh "h"; let t ← fresh "t"; let c ← c.q (t, h, ρ)
      bindE [xs] 1 s!"(listRec (_. Nat * {tyS B}) {close z} ({h} {t} {t}h. {close c}) {xs.v})"
  | _, B, .listFold z c xs, ρ => do
      let z ← z.q ρ; let xs ← xs.q ρ; let h ← fresh "h"; let t ← fresh "t"; let ih ← fresh "ih"
      let c ← c.q (ih, t, h, ρ)
      bindE [z, xs] 1 s!"(listRec (_. Nat * {tyS B}) (0, {z.v}) ({h} {t} {t}h. tick 1 (bnd {t}h (fun {ih} => {close c}))) {xs.v})"
  | _, .arr A _, .lam body, ρ => do
      let x ← fresh "x"; let b ← body.q (x, ρ); return pureE [] s!"(fun ({x} : {tyS A}) => {close b})"
  | _, _, .app f u, ρ => do let f ← f.q ρ; let u ← u.q ρ; bindE [f, u] 1 s!"({f.v} {u.v})"
  | _, _, .letIn (A := A) e body, ρ => do
      let e ← e.q ρ; let x ← fresh "x"; let b ← body.q (x, ρ)
      bindE [e] 1 s!"((fun ({x} : {tyS A}) => {close b}) {e.v})"

def quoteEntry (name : String) (es : ExportSig) (e : IRExpr [] es.toIRTy) : String :=
  let q := (e.q ()).run' 0 |>.run
  let ps := es.inputs.zipIdx.map fun (D, i) => (s!"arg{i}", tyS D.toIR)
  let call := ps.foldl (fun acc (x, _) => s!"(bnd {acc} (fun f => tick 1 (f {x})))") (close q)
  s!"def {name} " ++ String.intercalate " " (ps.map fun (x, t) => s!"({x} : {t})") ++
    s!" : Nat * {tyS es.output.toIR} :=\n  {call}\n"
end Feijoa.Extract
