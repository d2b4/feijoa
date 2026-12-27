import Feijoa.Frontend.Resolve.Check.Sound
import Feijoa.Rules.Link

/-!
# The list of axioms in modules that are checked separately

The check of one module records, for each of its declarations, every axiom that the declaration
depends on, imports included. If the record of the module's view of its imports agrees with the
library's (`LedgersAgree`), then so does its record of its own declarations, and the library's list
of axioms stays sound when the module is added (`AssumptionsSound.link`).
-/

namespace Feijoa.Syntax

open Feijoa.Frontend

mutual
  theorem Ty.deps_cmap {d n : Nat} (f : DeclId → DeclId) :
      (A : Ty d n) → tyDeps (A.cmap f) = (tyDeps A).map f
    | .empty | .unit | .bool | .nat | .s1 => rfl
    | .sum A B => by simp only [Ty.cmap, tyDeps, List.map_append, A.deps_cmap, B.deps_cmap]
    | .pi A B => by simp only [Ty.cmap, tyDeps, List.map_append, A.deps_cmap, B.deps_cmap]
    | .sigma A B => by simp only [Ty.cmap, tyDeps, List.map_append, A.deps_cmap, B.deps_cmap]
    | .pathP A a0 a1 => by simp only [Ty.cmap, tyDeps, List.map_append, A.deps_cmap, a0.deps_cmap, a1.deps_cmap]
    | .u _ => rfl
    | .el a => by simp only [Ty.cmap, tyDeps, a.deps_cmap]
    | .glue _ T e B => by simp only [Ty.cmap, tyDeps, List.map_append, T.deps_cmap, e.deps_cmap, B.deps_cmap]
    | .list A | .susp A | .trunc A => by simp only [Ty.cmap, tyDeps, A.deps_cmap]
    | .id A a0 a1 => by simp only [Ty.cmap, tyDeps, List.map_append, A.deps_cmap, a0.deps_cmap, a1.deps_cmap]
    | .quot A R => by simp only [Ty.cmap, tyDeps, List.map_append, A.deps_cmap, R.deps_cmap]
    | .pushout A B C f0 g0 => by
        simp only [Ty.cmap, tyDeps, List.map_append, A.deps_cmap, B.deps_cmap, C.deps_cmap, f0.deps_cmap, g0.deps_cmap]

  theorem Tm.deps_cmap {d n : Nat} (f : DeclId → DeclId) :
      (t : Tm d n) → tmDeps (t.cmap f) = (tmDeps t).map f
    | .var _ | .tt | .true | .false | .zero | .natLit _ | .abort | .nil | .base | .loop _
    | .north | .south => rfl
    | .const _ _ => rfl
    | .emptyRec C t => by simp only [Tm.cmap, tmDeps, List.map_append, C.deps_cmap, t.deps_cmap]
    | .boolRec C t u0 u1 => by simp only [Tm.cmap, tmDeps, List.map_append, C.deps_cmap, t.deps_cmap, u0.deps_cmap, u1.deps_cmap]
    | .succ t | .inl t | .inr t | .fst t | .snd t | .plam t | .papp t _
    | .lift t | .cList t | .merid t _ | .cSusp t | .inTrunc t | .cTrunc t | .quotIn t
    | .inlP t | .inrP t => by
        simp only [Tm.cmap, tmDeps, t.deps_cmap]
    | .natRec C z s t => by simp only [Tm.cmap, tmDeps, List.map_append, C.deps_cmap, z.deps_cmap, s.deps_cmap, t.deps_cmap]
    | .sumRec C u v t => by simp only [Tm.cmap, tmDeps, List.map_append, C.deps_cmap, u.deps_cmap, v.deps_cmap, t.deps_cmap]
    | .lam A t => by simp only [Tm.cmap, tmDeps, List.map_append, A.deps_cmap, t.deps_cmap]
    | .app fn u | .pair fn u | .split _ fn _ u | .cSum fn u | .cPi fn u | .cSigma fn u
    | .cons fn u | .squash fn u _ | .cQuot fn u => by simp only [Tm.cmap, tmDeps, List.map_append, fn.deps_cmap, u.deps_cmap]
    | .com A _ _ _ t b | .fhcom A _ _ _ t b => by simp only [Tm.cmap, tmDeps, List.map_append, A.deps_cmap, t.deps_cmap, b.deps_cmap]
    | .ann t A => by simp only [Tm.cmap, tmDeps, List.map_append, t.deps_cmap, A.deps_cmap]
    | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cS1 _ => rfl
    | .cU _ _ => rfl
    | .cPathP a a0 a1 => by simp only [Tm.cmap, tmDeps, List.map_append, a.deps_cmap, a0.deps_cmap, a1.deps_cmap]
    | .cGlue _ t e b => by simp only [Tm.cmap, tmDeps, List.map_append, t.deps_cmap, e.deps_cmap, b.deps_cmap]
    | .glueTm _ T e B t a => by
        simp only [Tm.cmap, tmDeps, List.map_append, T.deps_cmap, e.deps_cmap, B.deps_cmap, t.deps_cmap, a.deps_cmap]
    | .unglue _ e B h => by simp only [Tm.cmap, tmDeps, List.map_append, e.deps_cmap, B.deps_cmap, h.deps_cmap]
    | .listRec C z c xs => by simp only [Tm.cmap, tmDeps, List.map_append, C.deps_cmap, z.deps_cmap, c.deps_cmap, xs.deps_cmap]
    | .s1Rec C b l x => by simp only [Tm.cmap, tmDeps, List.map_append, C.deps_cmap, b.deps_cmap, l.deps_cmap, x.deps_cmap]
    | .suspRec C nTerm sTerm m x => by
        simp only [Tm.cmap, tmDeps, List.map_append, C.deps_cmap, nTerm.deps_cmap, sTerm.deps_cmap, m.deps_cmap, x.deps_cmap]
    | .coeHit A _ _ b => by simp only [Tm.cmap, tmDeps, List.map_append, A.deps_cmap, b.deps_cmap]
    | .truncRec C fn sq x => by simp only [Tm.cmap, tmDeps, List.map_append, C.deps_cmap, fn.deps_cmap, sq.deps_cmap, x.deps_cmap]
    | .idIn _ p => by simp only [Tm.cmap, tmDeps, p.deps_cmap]
    | .idRec A a0 C dTerm e => by
        simp only [Tm.cmap, tmDeps, List.map_append, A.deps_cmap, a0.deps_cmap, C.deps_cmap, dTerm.deps_cmap, e.deps_cmap]
    | .cId a a0 a1 => by simp only [Tm.cmap, tmDeps, List.map_append, a.deps_cmap, a0.deps_cmap, a1.deps_cmap]
    | .quotEq a0 a1 rel _ | .glueP a0 a1 rel _ => by simp only [Tm.cmap, tmDeps, List.map_append, a0.deps_cmap, a1.deps_cmap, rel.deps_cmap]
    | .quotTrunc x y p q _ _ => by simp only [Tm.cmap, tmDeps, List.map_append, x.deps_cmap, y.deps_cmap, p.deps_cmap, q.deps_cmap]
    | .quotRec C fn eq tr x => by
        simp only [Tm.cmap, tmDeps, List.map_append, C.deps_cmap, fn.deps_cmap, eq.deps_cmap, tr.deps_cmap, x.deps_cmap]
    | .pushoutRec M fl fr fg x => by
        simp only [Tm.cmap, tmDeps, List.map_append, M.deps_cmap, fl.deps_cmap, fr.deps_cmap, fg.deps_cmap, x.deps_cmap]
    | .cPushout a b c f0 g0 => by
        simp only [Tm.cmap, tmDeps, List.map_append, a.deps_cmap, b.deps_cmap, c.deps_cmap, f0.deps_cmap, g0.deps_cmap]
end


theorem Decl.deps_cmap (f : DeclId → DeclId) (d : Decl) :
    declDeps (d.cmap f) = (declDeps d).map f := by
  cases d with
  | mk A k u => cases k <;> simp only [declDeps, Decl.cmap, DeclKind.cmap, Ty.deps_cmap, Tm.deps_cmap, List.map_append]

end Feijoa.Syntax

namespace Feijoa.Frontend

open Feijoa.Syntax Feijoa.Rules

/-- For every declaration of `S`, the ledger `K` records the axioms that `L` records, renumbered
    by `f`. -/
def LedgersAgree (f : DeclId → DeclId) (S : Sig) (L K : List (DeclId × List DeclId)) : Prop :=
  ∀ c, c < S.len → ∀ a, a ∈ lookupAssumptions K (f c) ↔ ∃ b ∈ lookupAssumptions L c, f b = a

/-- Whether a ledger is sound depends only on which axioms it records, not on their order. -/
theorem AssumptionsSound.congr {S : Sig} {K K' : List (DeclId × List DeclId)}
    (h : AssumptionsSound S K)
    (hK : ∀ c a, a ∈ lookupAssumptions K' c ↔ a ∈ lookupAssumptions K c) : AssumptionsSound S K' :=
  ⟨fun c a ha => h.1 c a ((hK c a).mp ha),
   fun c ty u hc => (hK c c).mpr (h.2.1 c ty u hc),
   fun c d dep a hc hd ha => (hK c a).mpr (h.2.2 c d dep a hc hd ((hK dep a).mp ha))⟩

theorem DeclKind.cmap_eq_axiomDecl_iff {f : DeclId → DeclId} {k : DeclKind} :
    k.cmap f = .axiomDecl ↔ k = .axiomDecl := by
  cases k <;> simp [DeclKind.cmap]

/-- The axioms that a module's check records for a new declaration are, renumbered, those that a
    check in the library would record. -/
theorem LedgersAgree.compute {f : DeclId → DeclId} {S : Sig} {L K : List (DeclId × List DeclId)}
    (h : LedgersAgree f S L K) {c : DeclId} {d : Decl} (hd : ∀ dep ∈ declDeps d, dep < S.len)
    (a : DeclId) :
    a ∈ (computeDeclAssumps L c d).map f ↔ a ∈ computeDeclAssumps K (f c) (d.cmap f) := by
  rw [List.mem_map, mem_computeDeclAssumps_iff, Decl.deps_cmap]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases mem_computeDeclAssumps_iff.mp hb with ⟨hk, rfl⟩ | ⟨dep, hdep, hb⟩
    · exact .inl ⟨DeclKind.cmap_eq_axiomDecl_iff.mpr hk, rfl⟩
    · exact .inr ⟨f dep, List.mem_map_of_mem hdep, (h dep (hd dep hdep) _).mpr ⟨b, hb, rfl⟩⟩
  · rintro (⟨hk, rfl⟩ | ⟨dep', hdep', ha⟩)
    · exact ⟨c, mem_computeDeclAssumps_iff.mpr (.inl ⟨DeclKind.cmap_eq_axiomDecl_iff.mp hk, rfl⟩), rfl⟩
    · obtain ⟨dep, hdep, rfl⟩ := List.mem_map.mp hdep'
      obtain ⟨b, hb, rfl⟩ := (h dep (hd dep hdep) a).mp ha
      exact ⟨b, mem_computeDeclAssumps_iff.mpr (.inr ⟨dep, hdep, hb⟩), rfl⟩

/-- The library's list of axioms stays sound when a declaration that a module's check accepted is
    added, with the axioms that the module's check recorded for it. -/
theorem AssumptionsSound.link {f : DeclId → DeclId} {S T : Sig} {L K : List (DeclId × List DeclId)}
    {d : Decl} (hK : AssumptionsSound T K) (h : LedgersAgree f S L K) (hl : f S.len = T.len)
    (hT : ∀ c d', T.lookup c = some d' → ∀ dep ∈ declDeps d', dep < T.len)
    (hd : ∀ dep ∈ declDeps d, dep < S.len) (hd' : ∀ dep ∈ declDeps d, f dep < T.len) :
    AssumptionsSound (T.snoc (d.cmap f))
      ((T.len, (computeDeclAssumps L S.len d).map f) :: K) := by
  refine (assumptionsSound_snoc (d := d.cmap f) hK hT ?_).congr fun c a => ?_
  · intro dep hdep
    rw [Decl.deps_cmap] at hdep
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hdep
    exact hd' b hb
  · by_cases hc : c = T.len
    · subst hc
      rw [lookupAssumptions_cons_eq, lookupAssumptions_cons_eq, h.compute hd, hl]
    · rw [lookupAssumptions_cons_ne hc, lookupAssumptions_cons_ne hc]

/-- The two ledgers still agree after the declaration is added to both. -/
theorem LedgersAgree.snoc {f : DeclId → DeclId} {S T : Sig} {L K : List (DeclId × List DeclId)}
    (h : LedgersAgree f S L K) (hl : f S.len = T.len) (hf : ∀ c, c < S.len → f c < T.len)
    (d : Decl) (v : List DeclId) :
    LedgersAgree f (S.snoc d) ((S.len, v) :: L) ((T.len, v.map f) :: K) := by
  intro c hc a
  rw [Sig.len_snoc] at hc
  by_cases hn : c = S.len
  · subst hn
    rw [hl, lookupAssumptions_cons_eq, lookupAssumptions_cons_eq, List.mem_map]
  · have hlt : c < S.len := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hc) hn
    rw [lookupAssumptions_cons_ne hn, lookupAssumptions_cons_ne (Nat.ne_of_lt (hf c hlt))]
    exact h c hlt a

end Feijoa.Frontend
