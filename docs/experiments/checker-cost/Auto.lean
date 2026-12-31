/-
Trial: how many of the functions on `cost_gaps.txt` get a count, and a linear bound, with no work by hand.
`auto.py` runs it on each function by itself.
-/
import CountSteps
open Lean Meta Elab Term Feijoa.Cost

def List.any.steps {α : Type u} (l : List α) (p : α → Bool) (s : α → Nat) : Nat := match l with
  | [] => 0 | x :: xs => s x + if p x then 0 else List.any.steps xs p s
def List.all.steps {α : Type u} (l : List α) (p : α → Bool) (s : α → Nat) : Nat := match l with
  | [] => 0 | x :: xs => s x + if p x then List.all.steps xs p s else 0

namespace Auto

initialize known : IO.Ref (Array Name) ← IO.mkRef #[]

/-- A name that may be private to a module of this library. -/
def find (n : Name) : CoreM (Option Name) := do
  let env ← getEnv
  if env.contains n then return some n
  for m in env.header.moduleNames do
    let p := mkPrivateNameCore m n
    if env.contains p then return some p
  return none

initialize done : IO.Ref (Array Name) ← IO.mkRef #[]

/-- Count `f`, and first every function that it calls and that has no count. -/
partial def count (depth : Nat) (stack : NameSet) (f : Name) : TermElabM Unit := do
  if (← getEnv).contains (stepsName f) then return
  if depth == 0 || stack.contains f then throwError "no count for {f}"
  let saved ← saveState
  let msg ← try countSteps .missing f; pure none catch e => pure (some (← e.toMessageData.toString))
  let some msg := msg | do done.modify (·.push f); return
  saved.restore
  -- "count_steps: g has no count. Give it one first"
  let parts := msg.splitOn " has no count"
  if parts.length < 2 then throwError msg
  let g := ((parts.head!.splitOn "count_steps: ").getLast!).trimAscii.toString
  let some g ← find (g.replace "✝" "").toName | throwError "cannot name {g}"
  try Term.withDeclName (stepsName g) (count (depth - 1) (stack.insert f) g)
  catch e => throwError "{e.toMessageData}"
  unless (← getEnv).contains (stepsName g) do throwError "no count for {g}"
  count (depth - 1) stack f

/-- `f.steps xs ≤ C * (sizes of the data in xs) + C` -/
def goal (f : Name) (C : Nat) : MetaM Expr := do
  let info ← getConstInfo (stepsName f)
  forallTelescope info.type fun xs _ => do
    let mut s : Expr := mkNatLit 0
    for x in xs do
      let t ← whnf (← inferType x)
      if t.isForall || t.isSort || (← isProp t) then continue
      if (← isClass? t).isSome then continue
      try s := mkNatAdd s (← mkAppOptM ``sizeOf #[some t, none, some x]) catch _ => pure ()
    let l := mkAppN (.const (stepsName f) (info.levelParams.map mkLevelParam)) xs
    mkForallFVars xs (← mkAppM ``LE.le #[l, mkNatAdd (mkNatMul (mkNatLit C) s) (mkNatLit C)])

def bound (f : Name) (known : Array Name) : TermElabM Name := do
  let hs := known.map mkIdent
  let st := mkIdent (stepsName f)
  let info ← getConstInfo (stepsName f)
  for C in [2, 12] do
    let type ← goal f C
    let tac ← `(by
      intros
      first
      | (unfold $st:ident; (repeat' split) <;> (try use_bounds [$hs,*]) <;> (try simp_all) <;> omega)
      | (fun_induction $st:ident <;> (repeat' split) <;> (try use_bounds [$hs,*]) <;> (try simp_all) <;> omega)
      | (fun_induction $st:ident <;> (repeat' split) <;> (try use_bounds [$hs,*]) <;> (try dsimp only at *) <;> grind))
    try
      let v ← withoutErrToSorry <| Term.withSynthesize <| elabTermEnsuringType tac type
      let v ← instantiateMVars v
      if v.hasSorry || v.hasExprMVar then continue
      let n := f ++ `auto_le
      addDecl (.thmDecl { name := n, levelParams := info.levelParams, type, value := v })
      return n
    catch _ => pure ()
  throwError "no bound"

def run (names : Array Name) : TermElabM Unit := do
  let out (f : Name) (s : String) : IO Unit := IO.eprintln s!"{(privateToUserName? f).getD f}\t{s}"
  for f in names do
    let t0 ← IO.monoMsNow
    let some f ← find f | out f "absent"; continue
    let r ← withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 }) do
      try Term.withDeclName (stepsName f) (count 12 {} f); pure none
      catch e => pure (some ((← e.toMessageData.toString).replace "\n" " "))
    if let some m := r then out f s!"nocount\t{(m.take 150)}"; continue
    -- the callees that were counted on the way
    let todo ← done.modifyGet fun a => (a, #[])
    for g in todo do
      if g == f then continue
      let s ← saveState
      let r ← withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 }) do
        try some <$> Term.withDeclName (g ++ `auto_le) (bound g (← known.get)) catch _ => pure none
      match r with | some n => known.modify (·.push n); out g "callee-bounded" | none => s.restore; out g "callee-counted"
    let s ← saveState
    let r ← withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 }) do
      try some <$> Term.withDeclName (f ++ `auto_le) (bound f (← known.get)) catch _ => pure none
    match r with
    | some n => known.modify (·.push n); out f s!"bounded\t{(← IO.monoMsNow) - t0}"
    | none => s.restore; out f s!"counted\t{(← IO.monoMsNow) - t0}"
end Auto

elab "auto_bounds " ns:ident+ : command => Command.liftTermElabM do Auto.run (ns.map (·.getId))
