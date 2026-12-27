/-
Throwaway spike, not for merge: an interpreter for Lean's compiled form (`Lean.IR`) that runs the
real `checkV2Files` / `extractV2FromFiles` and counts IR steps, allocations and calls per function.

It interprets the IR stored with the compiled modules, so no Feijoa source is changed or duplicated.
`isShared` always answers true, so a cell is never reused and "allocations" is higher than the
runtime's count. Run it with `run.sh` in this directory.
-/
import Lean
open Lean IR

inductive V where
  | obj (tag : Nat) (fs : Array V) (sc : List (Nat × Nat × V))
  | clo (f : Name) (args : Array V)
  | files
  | nat (n : Nat) | int (n : Int) | str (s : String) | arr (a : Array V) | u (n : Nat) | er
deriving Inhabited

structure Fn where
  name : Name
  ps : Array Param
  body : Option FnBody
  maxVar : Nat
  calls : IO.Ref Nat

structure Ctx where
  fns : Std.HashMap Name Fn
  consts : IO.Ref (Std.HashMap Name V)
  steps : IO.Ref Nat
  allocs : IO.Ref Nat
  prims : IO.Ref Nat
  fm : Std.HashMap String String

def V.n : V → Nat | .nat n | .u n => n | .obj t _ _ => t | .int i => i.toNat | _ => 0
def V.i : V → Int | .int i => i | .nat n => n | .u n => n | .obj t _ _ => t | _ => 0
def b (x : Bool) : V := .u (if x then 1 else 0)
def V.isEr : V → Bool | .er => true | _ => false
def u32 (n : Nat) : V := .u (n % 2^32)
def usz (n : Nat) : V := .u (n % 2^64)
partial def toL : V → Array V → Array V
  | .obj 1 fs _, acc => toL fs[1]! (acc.push fs[0]!)
  | _, acc => acc
def ofL (l : List V) : V := l.foldr (fun x acc => .obj 1 #[x, acc] []) (.obj 0 #[] [])

def prim (n : Name) (as0 : Array V) : Except String V :=
  let as := as0.filter (!·.isEr)
  match n.toString, as.toList with
  | "Nat.add", [x, y] => .ok (.nat (x.n + y.n)) | "Nat.sub", [x, y] => .ok (.nat (x.n - y.n))
  | "Nat.mul", [x, y] => .ok (.nat (x.n * y.n)) | "Nat.div", [x, y] => .ok (.nat (x.n / y.n))
  | "Nat.mod", [x, y] => .ok (.nat (x.n % y.n)) | "Nat.gcd", [x, y] => .ok (.nat (Nat.gcd x.n y.n))
  | "Nat.pow", [x, y] => .ok (.nat (x.n ^ y.n))
  | "Nat.decEq", [x, y] | "Nat.beq", [x, y] => .ok (b (x.n == y.n))
  | "Nat.decLt", [x, y] => .ok (b (x.n < y.n))
  | "Nat.decLe", [x, y] | "Nat.ble", [x, y] => .ok (b (x.n ≤ y.n))
  | "UInt8.decEq", [x, y] | "UInt32.decEq", [x, y] | "USize.decEq", [x, y] => .ok (b (x.n == y.n))
  | "UInt32.decLe", [x, y] => .ok (b (x.n ≤ y.n))
  | "UInt8.land", [x, y] => .ok (.u (x.n &&& y.n)) | "UInt32.add", [x, y] => .ok (u32 (x.n + y.n))
  | "USize.sub", [x, y] => .ok (usz (x.n + 2^64 - y.n)) | "USize.ofNat", [x] | "USize.ofNatLT", [x] => .ok (usz x.n)
  | "UInt32.ofBitVec", [x] | "Char.ofNatAux", [x] => .ok (u32 x.n)
  | "System.Platform.getNumBits", _ => .ok (.nat 64) | "USize.repr", [x] => .ok (.str (toString x.n))
  | "getObjTagNat", [x] => .ok (.nat x.n)
  | "Int.ofNat", [x] => .ok (.int x.n) | "Int.decLt", [x, y] => .ok (b (x.i < y.i))
  | "Int.decLe", [x, y] => .ok (b (x.i ≤ y.i)) | "Int.natAbs", [x] => .ok (.nat x.i.natAbs)
  | "Int.add", [x, y] => .ok (.int (x.i + y.i)) | "Int.mul", [x, y] => .ok (.int (x.i * y.i))
  | "Int.neg", [x] => .ok (.int (-x.i)) | "Int.ediv", [x, y] => .ok (.int (x.i / y.i))
  | "Array.mk", [l] => .ok (.arr (toL l #[])) | "Array.toList", [.arr a] => .ok (ofL a.toList)
  | "Array.mkEmpty", _ => .ok (.arr #[]) | "Array.size", [.arr a] => .ok (.nat a.size)
  | "Array.push", [.arr a, x] => .ok (.arr (a.push x)) | "Array.push", [.arr a] => .ok (.arr (a.push .er))
  | "Array.ugetBorrowed", [.arr a, i] | "Array.getInternalBorrowed", [.arr a, i]
  | "Array.getInternal", [.arr a, i] => .ok (a[i.n]!)
  | "Array.set", [.arr a, i, x] => .ok (.arr (a.set! i.n x))
  | "String.ofList", [l] => .ok (.str (String.ofList ((toL l #[]).toList.map fun c => Char.ofNat c.n)))
  | "String.append", [.str a, .str c] => .ok (.str (a ++ c))
  | "String.utf8ByteSize", [.str a] => .ok (.nat a.utf8ByteSize)
  | "String.getUTF8Byte", [.str a, i] => .ok (.u (a.toUTF8.get! i.n).toNat)
  | "String.decodeChar", [.str a, i] | "String.Pos.Raw.get", [.str a, i] => .ok (.u (String.Pos.Raw.get a ⟨i.n⟩).toNat)
  | "String.Pos.Raw.next", [.str a, i] => .ok (.nat (String.Pos.Raw.next a ⟨i.n⟩).byteIdx)
  | "String.Pos.Raw.atEnd", [.str a, i] => .ok (b (String.Pos.Raw.atEnd a ⟨i.n⟩))
  | "String.Pos.Raw.extract", [.str a, i, j] => .ok (.str (String.Pos.Raw.extract a ⟨i.n⟩ ⟨j.n⟩))
  | s, _ => .error s!"primitive {s} with {as0.size} arguments"

@[inline] def tick (r : IO.Ref Nat) : IO Unit := r.modify (· + 1)

partial def mx : FnBody → Nat
  | .vdecl x _ _ k => max x.idx (mx k)
  | .jdecl _ xs v k => max (xs.foldl (fun m p => max m p.x.idx) 0) (max (mx v) (mx k))
  | .case _ _ _ cs => cs.foldl (fun m a => max m (mx a.body)) 0
  | .ret _ | .jmp .. | .unreachable => 0
  | k => mx k.body

mutual
partial def call (c : Ctx) (f : Name) (args : Array V) : IO V := do
  match c.fns[f]? with
  | none => match f with
    | .str p "_boxed" => call c p args
    | _ => throw (.userError s!"no function {f}")
  | some d =>
    tick d.calls
    match d.body with
    | none => tick c.prims; match prim f args with | .ok v => pure v | .error e => throw (.userError e)
    | some bd =>
      if args.isEmpty then
        if let some v := (← c.consts.get)[f]? then return v
        let v ← exec c bd (Array.replicate (d.maxVar + 1) .er) []
        c.consts.modify (·.insert f v); return v
      let mut fr := Array.replicate (d.maxVar + 1) V.er
      for h : i in [0:d.ps.size] do fr := fr.set! d.ps[i].x.idx (args.getD i .er)
      exec c bd fr []

partial def apply (c : Ctx) (f : V) (args : Array V) : IO V := do
  if args.isEmpty then return f
  match f with
  | .files => match args[0]! with
    | .str p => pure (match c.fm[p]? with | some s => .obj 1 #[.str s] [] | none => .obj 0 #[] [])
    | _ => throw (.userError "files")
  | .clo n as =>
    let ar := (c.fns[n]?.map (·.ps.size)).getD (match n with | .str p _ => (c.fns[p]?.map (·.ps.size)).getD 0 | _ => 0)
    let all := as ++ args
    if all.size < ar then tick c.allocs; return .clo n all
    else let r ← call c n (all.extract 0 ar); apply c r (all.extract ar all.size)
  | _ => throw (.userError "apply: not a closure")

partial def exec (c : Ctx) (bd : FnBody) (fr : Array V) (jps : List (Nat × Array Param × FnBody)) : IO V := do
  let arg (a : Arg) : V := match a with | .var x => fr[x.idx]! | .erased => .er
  match bd with
  | .vdecl x ty e k =>
    tick c.steps
    match e, k with
    | .fap f ys, .ret (.var z) => if z.idx == x.idx then return ← call c f (ys.map arg)
    | _, _ => pure ()
    let v ← match e with
      | .ctor i ys => if ty.isScalar then pure (V.u i.cidx) else do
          if i.isRef then tick c.allocs
          pure (.obj i.cidx (ys.map arg) [])
      | .reuse _ i _ ys => do tick c.allocs; pure (.obj i.cidx (ys.map arg) [])
      | .reset _ y => pure fr[y.idx]!
      | .proj i y => match fr[y.idx]! with
          | .obj _ fs _ => pure fs[i]! | _ => throw (.userError "proj")
      | .uproj n y => match fr[y.idx]! with
          | .obj _ _ sc => pure ((sc.find? (fun t => t.1 == n && t.2.1 == 0)).map (·.2.2) |>.getD (.u 0)) | _ => throw (.userError "uproj")
      | .sproj n o y => match fr[y.idx]! with
          | .obj _ _ sc => pure ((sc.find? (fun t => t.1 == n && t.2.1 == o)).map (·.2.2) |>.getD (.u 0)) | _ => throw (.userError "sproj")
      | .fap f ys => call c f (ys.map arg)
      | .pap f ys => do tick c.allocs; pure (.clo f (ys.map arg))
      | .ap f ys => apply c fr[f.idx]! (ys.map arg)
      | .box _ y | .unbox y => pure fr[y.idx]!
      | .lit (.num n) => pure (if ty.isScalar then .u n else .nat n)
      | .lit (.str s) => pure (.str s)
      | .isShared _ => pure (.u 1)
    exec c k (fr.set! x.idx v) jps
  | .jdecl j xs v k => exec c k fr ((j.idx, xs, v) :: jps)
  | .set x i y k => match fr[x.idx]! with
      | .obj t fs sc => exec c k (fr.set! x.idx (.obj t (fs.set! i (arg y)) sc)) jps
      | _ => throw (.userError "set")
  | .setTag x t k => match fr[x.idx]! with
      | .obj _ fs sc => exec c k (fr.set! x.idx (.obj t fs sc)) jps
      | _ => throw (.userError "setTag")
  | .uset x i y k => match fr[x.idx]! with
      | .obj t fs sc => exec c k (fr.set! x.idx (.obj t fs ((i, 0, fr[y.idx]!) :: sc))) jps
      | _ => throw (.userError "uset")
  | .sset x i o y _ k => match fr[x.idx]! with
      | .obj t fs sc => exec c k (fr.set! x.idx (.obj t fs ((i, o, fr[y.idx]!) :: sc))) jps
      | _ => throw (.userError "sset")
  | .inc _ _ _ _ k | .dec _ _ _ _ k | .del _ k => exec c k fr jps
  | .case _ x _ cs =>
    tick c.steps
    let t := (fr[x.idx]!).n
    for a in cs do
      match a with
      | .ctor i k => if i.cidx == t then return ← exec c k fr jps
      | .default k => return ← exec c k fr jps
    throw (.userError "case: no alternative")
  | .ret a => pure (arg a)
  | .jmp j ys =>
    match jps.find? (·.1 == j.idx) with
    | none => throw (.userError "jmp")
    | some (_, xs, k) =>
      let vs := ys.map arg
      let mut fr := fr
      for h : i in [0:xs.size] do fr := fr.set! xs[i].x.idx vs[i]!
      exec c k fr jps
  | .unreachable => throw (.userError "unreachable")
end

partial def show' : Nat → V → String
  | 0, _ => "…"
  | k+1, .obj t fs _ => match toL (.obj t fs []) #[] with
      | l => if t == 1 && fs.size == 2 && l.size > 0 && l.all (fun x => match x with | .u _ => true | _ => false) then "'" ++ String.ofList (l.toList.map fun c => Char.ofNat c.n) ++ "'"
             else s!"({t}{String.join (fs.toList.map fun f => " " ++ show' k f)})"
  | _, .nat n => toString n | _, .u n => s!"u{n}" | _, .str s => s | _, .er => "_" | _, .clo n _ => s!"<{n}>" | _, _ => "?"
def Vtag : V → String | .obj t _ _ => s!"obj {t}" | .u n => s!"u {n}" | .nat n => s!"nat {n}" | _ => "?"

unsafe def main (argv : List String) : IO UInt32 := do
  let mode :: root :: tsv :: files := argv | throw (.userError "usage")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Feijoa }] {} (loadExts := false)
  let mut fns : Std.HashMap Name Fn := {}
  let mut ds : Std.HashMap Name IR.Decl := {}
  for i in [0:env.header.moduleNames.size] do
    for d in declMapExt.getModuleEntries env i do ds := ds.insert d.name d
    for d in declMapExt.getModuleIREntries env i do ds := ds.insert d.name d
  for (n, d) in ds do
    let body := match d with | .fdecl (body := bd) .. => if isExtern env n then none else some bd | _ => none
    let mv := d.params.foldl (fun m p => max m p.x.idx) (match d with | .fdecl (body := bd) .. => mx bd | _ => 0)
    fns := fns.insert n ⟨n, d.params, body, mv, ← IO.mkRef 0⟩
  let mut fm : Std.HashMap String String := {}
  for f in files do
    match f.splitOn "=" with
    | [p, q] => fm := fm.insert p (← IO.FS.readFile q)
    | _ => throw (.userError "file arg")
  let c : Ctx := ⟨fns, ← IO.mkRef {}, ← IO.mkRef 0, ← IO.mkRef 0, ← IO.mkRef 0, fm⟩
  let look : V := .files
  let t0 ← IO.monoMsNow
  let r ← if mode == "check" then call c `Feijoa.CLI.checkV2Files #[look, .str root, .nat 1024]
    else call c `Feijoa.CLI.extractV2FromFiles #[look, .str root, .str mode, .nat 1024, .u 0, .u 0, .u 0]
  let t1 ← IO.monoMsNow
  IO.println s!"{root} {mode}: result {Vtag r} (1 = ok), IR steps {← c.steps.get}, allocations {← c.allocs.get}, primitive calls {← c.prims.get}, {t1 - t0} ms"
  if Vtag r != "obj 1" then IO.println ((show' 9 r).take 1500)
  let mut rows : Array (String × Nat) := #[]
  for (n, d) in c.fns do
    let k ← d.calls.get
    if k > 0 then rows := rows.push (n.toString, k)
  IO.FS.writeFile tsv ("\n".intercalate (rows.map fun (a, k) => s!"{k}\t{a}").toList)
  return 0
