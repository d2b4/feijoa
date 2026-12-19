import Feijoa.Syntax.FastSubst.Defs

/-!
# The shape of `FastTSub.applyVar` (issue #387)

`FastTSub.applyVar` is the variable case of `{Ty,Tm}.tsubstFastAt`. Each equation below states, for
one substitution that carries terms, what it does to a variable under `dd` dimension and `td` term
binders: a bound variable stays as it is, and a hit is exactly one `shiftTerm dd td`, one pass that
moves the substituted term under all `td` binders at once. `Feijoa/Audit.lean` pins these together
with the binder equations of `tsubstFastAt` and the cases of `shiftTerm` in `FastSubst/Sound.lean`,
and checks that each is proved by `rfl`. A definitional proof is what makes them a guard on the
cost: a substitution that shifts once per binder computes the same terms, so an extensional proof
of these statements would still go through, but it does not unfold to `shiftTerm dd td`.

The statements name only the plain functions (`applyVar`, `shiftTerm`), not the `MonadTick`
sources they run today, so they stay true when those sources are retired (#389).
-/

namespace Feijoa.Syntax

theorem FastTSub.applyVar_single {d0 m0 d n : Nat} (u : Tm d0 m0) (dd td : Nat)
    (hd : d0 + dd = d) (hn : m0 + 1 + td = n) (x : Fin n) :
    (FastTSub.single u).applyVar dd td hd hn x =
      if hlt : x.val < td then .var ⟨x.val, by omega⟩
      else if h0 : x.val = td then shiftTerm dd td hd u
      else .var ⟨x.val - 1, by omega⟩ := rfl

theorem FastTSub.applyVar_pair2 {d0 m0 d n : Nat} (u1 u0 : Tm d0 m0) (dd td : Nat)
    (hd : d0 + dd = d) (hn : m0 + 2 + td = n) (x : Fin n) :
    (FastTSub.pair2 u1 u0).applyVar dd td hd hn x =
      if hlt : x.val < td then .var ⟨x.val, by omega⟩
      else if h0 : x.val = td then shiftTerm dd td hd u0
      else if h1 : x.val = td + 1 then shiftTerm dd td hd u1
      else .var ⟨x.val - 2, by omega⟩ := rfl

theorem FastTSub.applyVar_pair3 {d0 m0 d n : Nat} (u2 u1 u0 : Tm d0 m0) (dd td : Nat)
    (hd : d0 + dd = d) (hn : m0 + 3 + td = n) (x : Fin n) :
    (FastTSub.pair3 u2 u1 u0).applyVar dd td hd hn x =
      if hlt : x.val < td then .var ⟨x.val, by omega⟩
      else if h0 : x.val = td then shiftTerm dd td hd u0
      else if h1 : x.val = td + 1 then shiftTerm dd td hd u1
      else if h2 : x.val = td + 2 then shiftTerm dd td hd u2
      else .var ⟨x.val - 3, by omega⟩ := rfl

theorem FastTSub.applyVar_replace0 {d0 m0 d n : Nat} (u : Tm d0 (m0 + 1)) (dd td : Nat)
    (hd : d0 + dd = d) (hn : m0 + 1 + td = n) (x : Fin n) :
    (FastTSub.replace0 u).applyVar dd td hd hn x =
      if _hlt : x.val < td then .var ⟨x.val, by omega⟩
      else if _h0 : x.val = td then shiftTerm dd td hd u
      else .var ⟨x.val, by omega⟩ := rfl

theorem FastTSub.applyVar_head {d0 m0 d n : Nat} (k : Nat) (u : Tm d0 (m0 + k + 1)) (dd td : Nat)
    (hd : d0 + dd = d) (hn : m0 + 1 + td = n) (x : Fin n) :
    (FastTSub.head k u).applyVar dd td hd hn x =
      if hlt : x.val < td then .var ⟨x.val, by omega⟩
      else if _h0 : x.val = td then shiftTerm dd td hd u
      else .var ⟨x.val + k, by omega⟩ := rfl

theorem FastTSub.applyVar_spine {d0 m0 k d n : Nat} (args : Array (Tm d0 m0))
    (hlen : args.size = k) (dd td : Nat)
    (hd : d0 + dd = d) (hn : m0 + k + td = n) (x : Fin n) :
    (FastTSub.spine args hlen).applyVar dd td hd hn x =
      if hlt : x.val < td then .var ⟨x.val, by omega⟩
      else if hsp : x.val < td + args.size then
        shiftTerm dd td hd (args[td + args.size - 1 - x.val]'(by omega))
      else .var ⟨x.val - args.size, by omega⟩ := rfl

end Feijoa.Syntax
