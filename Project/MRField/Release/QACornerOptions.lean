import MRField.Release.QACornerNormalize
import MRField.Release.QACornerSilent

/-!
# Local charts from proper vertices and the inertia graph

At a moving place we require membership in the condition chosen by
the vertex only at the available options. The inertia generator belongs
to exactly one of the two ramified actions.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace QACorner.Facets
open Finset MRChecks MRChecks.Faces MRChecks.Interpolation
variable {ι G A R U : Type} [Group G] [Group A] [DecidableEq ι] [CommRing R]
    [AddCommGroup U] [Module R U]
    {π : R} {z : ι} {J : Finset ι}
    {F : Facets π z J G U} (τ : A → G) {a : A} {L P : Submodule R (A → U)}
    {i : ι} {I : Finset ι}

structure Options (F : Facets π z J G U) (τ : A → G) (i : ι)
    (L P : Submodule R (A → U)) : Prop where
  lo : Sat π L
  hi : Sat π P
  proper : ∀ H ⊂ insert z J, eval π (F.atSite τ) H ∈ if i ∈ H then P else L

omit [Group A] in
theorem option_chart (d : F.Options τ i L P) (set : insert i I = insert z J)
    (out : i ∉ I) (many : I.Nonempty) (tr : Transverse π L P) :
    Chart π L P (F.atSite τ) i I := by
  refine ⟨d.lo,d.hi,tr,out,many,?_,?_,by rw [set]; exact F.top τ⟩
  · intro H h
    have sub : H ⊂ insert z J := by
      rw [← set]
      exact Finset.ssubset_of_subset_of_ssubset h (ssubset_insert out)
    simpa only [ite_eq_right (notMem_mono h out)] using d.proper H sub
  intro H h
  obtain ⟨s,ne⟩ := Finset.ssubset_iff_subset_ne.mp h
  have sub : insert i H ⊂ insert z J := by
    rw [← set]
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.insert_subset_insert i s,fun e => ne ?_⟩
    have eq := congrArg (fun T : Finset ι => T.erase i) e
    simpa only [erase_insert (notMem_mono s out),erase_insert out] using eq
  simpa only [ite_eq_left (mem_insert_self i H)] using d.proper _ sub

theorem option_zero (d : F.Options τ i L P) (set : insert i I = insert z J)
    (out : i ∉ I) (many : I.Nonempty) (r : Rotation π a L)
    (zero : ∀ x ∈ P, x a = 0) : Chart π L P (F.atSite τ) i I :=
  option_chart τ d set out many (r.active F.regular zero)

theorem option_one (d : F.Options τ i L P) (set : insert i I = insert z J)
    (out : i ∉ I) (many : I.Nonempty) (r : Rotation π a P)
    (zero : ∀ x ∈ L, x a = 0) : Chart π L P (F.atSite τ) i I :=
  option_chart τ d set out many (r.transverse F.regular zero)

omit [Group A] in
theorem old_off (d : F.OldFixed τ L) (zero : ∀ x ∈ L, x a = 0) :
    F.OldSilent (τ a) := by
  apply OldSilent.of_zero
  intro I hi
  rw [← F.eval_at τ,zero _ (d.2 I hi)]
  exact Submodule.zero_mem _

omit [Group A] in
theorem silent_off (d : F.fixed τ L) (zero : ∀ x ∈ L, x a = 0) :
    F.Silent (τ a) := by
  intro I hi
  rw [← F.eval_at τ,zero _ (d.2 I hi)]
  exact Submodule.zero_mem _

end QACorner.Facets
#print axioms QACorner.Facets.option_chart
#print axioms QACorner.Facets.option_zero
#print axioms QACorner.Facets.option_one
#print axioms QACorner.Facets.old_off
#print axioms QACorner.Facets.silent_off
