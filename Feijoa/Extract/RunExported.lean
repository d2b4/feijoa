import Feijoa.Extract.Runtime

/-!
# What the shared wrapper of an extracted program computes (issue #411)

`runExportedChars` (`Runtime.lean`) is the pure part of every extracted program's `main`: the
emitted `main` is one call to `exportedMain`, which runs it on `exportSig` and `exported`, and
`feijoa extract --run` runs it on `prog.sig` and `prog.ir.eval ()` through `CLI.evalExtracted`.
The two theorems here say what it returns: a success is `encodeJsonChars` of `evalArgs` applied
to the decoded arguments, and an error is exactly a decoding error. They stay within
`[propext, Quot.sound]`, because `runExportedChars` works on `List Char` only.

What stays unproved is `exportedMain`'s `IO` around the call (reading the argument or standard
input, printing, the exit code) and `exportSig`'s printed text ([native-tcb.md](../../docs/design/native-tcb.md), G2).
-/

namespace Feijoa.Extract

/-- **Success of the shared wrapper (issue #411):** `runExportedChars` succeeds with `s` exactly
    when `input` decodes as arguments `vals` of `es` and `s` is `encodeJsonChars` of `evalArgs`
    applied to `f` and `vals`. -/
theorem runExportedChars_ok {es : ExportSig} {f : es.toIRTy.denote} {input s : List Char} :
    runExportedChars es f input = .ok s ↔
      ∃ vals : HostArgs es.inputs,
        decodeArgsChars es.inputs input = .ok vals ∧
        s = encodeJsonChars es.output (evalArgs es.inputs es.output f vals) := by
  unfold runExportedChars
  cases hDec : decodeArgsChars es.inputs input with
  | error e =>
      constructor
      · intro h; cases h
      · rintro ⟨_, h, _⟩; cases h
  | ok vals =>
      constructor
      · intro h
        injection h with h
        exact ⟨vals, rfl, h.symm⟩
      · rintro ⟨vals', h, hs⟩
        injection h with h
        subst h; subst hs; rfl

/-- **Failure of the shared wrapper (issue #411):** `runExportedChars` fails with `e` exactly
    when decoding the arguments fails with `e`; evaluation and encoding never fail. -/
theorem runExportedChars_error {es : ExportSig} {f : es.toIRTy.denote} {input : List Char}
    {e : CodecErr} :
    runExportedChars es f input = .error e ↔ decodeArgsChars es.inputs input = .error e := by
  unfold runExportedChars
  cases decodeArgsChars es.inputs input with
  | error e' =>
      dsimp only
      constructor
      · intro h; cases h; rfl
      · intro h; cases h; rfl
  | ok vals =>
      dsimp only
      constructor
      · intro h; cases h
      · intro h; cases h

end Feijoa.Extract
