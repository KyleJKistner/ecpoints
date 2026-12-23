import MRField.Release.QACornerDivide
import MRField.Release.QACornerOld

/-!
# Passing the inertia tests through the normalization

At the anchor it suffices to compare with the empty vertex after
projection. At the new prime only one proper singleton is required.
The related pointwise coefficient test supplies the old-sheet start.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace QACorner.Facets.Division
open Finset MRChecks MRChecks.Interpolation MRChecks.Power
variable {ι G R U V : Type} [Group G] [DecidableEq ι] [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    {π : R} {z : ι} {J : Finset ι}
    {F : Facets π z J G U} {u : U →ₗ[R] V} {h : ℕ} (d : Division F u h)

theorem high (g : G) {I : Finset ι} (hi : I ⊂ insert z J)
    {n : ℕ} (e : u (eval π (F.raw g) I) ∈ multiples π (h+n) V) :
    eval π (d.facets.raw g) I ∈ multiples π n V :=
  cancel (h := h) (by rw [d.vertex g hi]; exact e) d.reg

theorem anchor (g : G)
    (first : u (eval π (F.raw g) ∅) ∈ multiples π (h+1) V)
    (same : ∀ I ⊆ J, u (eval π (F.raw g) I - eval π (F.raw g) ∅) ∈
      multiples π (h+(#J+1)) V) : d.facets.OldSilent g := by
  have sub (I) (hi : I ⊆ J) : I ⊂ insert z J :=
    Finset.ssubset_of_subset_of_ssubset hi (ssubset_insert F.out)
  refine ⟨_,d.high g (sub _ (empty_subset _)) first,fun I hi => ?_⟩
  refine d.close g (sub I hi) ?_
  rw [d.vertex g (sub _ (empty_subset _)),← map_sub]
  exact same _ hi

theorem fresh (g : G) (many : J.Nonempty)
    (second : u (eval π (F.raw g) {z}) ∈ multiples π (h+2) V) :
    eval π (d.facets.raw g) {z} ∈ multiples π 2 V := by
  apply d.high _ _ second
  refine ⟨singleton_subset_iff.mpr (mem_insert_self _ _),?_⟩
  intro h
  obtain ⟨i,hi⟩ := many
  exact F.out ((mem_singleton.mp (h (mem_insert_of_mem hi))) ▸ hi)

theorem starting (τ : ι → G) (l : List ι)
    (initial : ∀ i, l.getLast? = some i → ∀ I ⊆ J,
      u (F.raw (τ i) I) ∈ multiples π (h+1) V) : d.facets.Starting τ l := by
  intro i hi I hI
  apply cancel (h := h) _ d.reg
  change π^h • d.coefficient (τ i) I ∈ _
  rw [d.coefficient_spec _ (Finset.ssubset_of_subset_of_ssubset hI (ssubset_insert F.out))]
  exact initial i hi I hI

end QACorner.Facets.Division
#print axioms QACorner.Facets.Division.high
#print axioms QACorner.Facets.Division.anchor
#print axioms QACorner.Facets.Division.fresh
#print axioms QACorner.Facets.Division.starting
