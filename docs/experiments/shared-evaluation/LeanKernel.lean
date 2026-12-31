/-! The issue's `f 1000`, evaluated by Lean's kernel. Time it with `lean LeanKernel.lean`, and subtract
the time of a file that holds only `theorem t : true = true := by decide +kernel`. -/

noncomputable def nxor (a b : Bool) : Bool :=
  @Bool.rec (fun _ => Bool) b (@Bool.rec (fun _ => Bool) true false b) a
noncomputable def f (n : Nat) : Bool := @Nat.rec (fun _ => Bool) true (fun _ ih => nxor ih ih) n
theorem t : f 1000 = false := by decide +kernel
