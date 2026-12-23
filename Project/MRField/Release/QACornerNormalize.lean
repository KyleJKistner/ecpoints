import MRField.Release.QACornerGraph

/-!
# The two test-prime alternatives from single inertia readings

The old option uses high agreement on the old face. At the fresh option
only one normalized vertex is needed, and only modulo π².
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace QACorner
open Finset MRChecks MRChecks.Faces MRChecks.Interpolation MRChecks.Power
variable {ι G A R U U' : Type} [Group G] [Group A] [DecidableEq ι] [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup U'] [Module R U']
    {π : R} {z : ι} {J : Finset ι}
    {F : Facets π z J G U} {F' : Facets π z J G U'}
    (τ : A → G) {a : A} {L P : Submodule R (A → U)} {K Q : Submodule R (A → U')}

omit [Group A] in
theorem regular_functions (h : regular π U) : regular π (A → U) := by
  intro n x y e
  funext g
  exact h n (congrFun e g)

theorem Facets.top_mod {u : G} (many : J.Nonempty) (h : F.OldSilent u) :
    F.raw u J ∈ multiples π 1 U := by
  obtain ⟨c,_,hc⟩ := h
  let f := fun I => F.raw u I - (if I = ∅ then c else 0)
  let L := multiples π (#J+1) U
  have low (I) (hi : I ⊆ J) : eval π f I ∈ L := by
    have e : eval π f I = eval π (F.raw u) I -
        eval π (fun H => if H = ∅ then c else 0) I := by
      simp only [eval,f,smul_sub,sum_sub_distrib]
    rw [e,eval_constant]
    exact hc I hi
  have e := Interpolation.proper π L f J
    (fun _ hi => low _ (Finset.ssubset_iff_subset_ne.mp hi).1)
  have t := L.sub_mem (low _ (Subset.refl J)) e
  rw [sub_sub_cancel,show f J = F.raw u J by simp [f,many.ne_empty]] at t
  exact final_digit π F.regular t

theorem Facets.anchor (dx : Chart π L P (F.atSite τ) z J)
    (r : Rotation π a L) (h : F.OldSilent (τ a)) : ∃ w, F.atSite τ J = π • w := by
  obtain ⟨w,hw⟩ := r.power F.regular (lower dx (Subset.refl J)) (Facets.top_mod dx.many h)
  rw [pow_one] at hw
  exact ⟨w,hw⟩

theorem Facets.fresh (dx : Chart π L P (F.atSite τ) z J)
    (r : Rotation π a P) (h : eval π (F.raw (τ a)) {z} ∈ multiples π 2 U) :
    ∃ w, eval π (F.atSite τ) {z} = π^2 • w := by
  have hv : eval π (F.atSite τ) {z} ∈ P := dx.high ∅ (empty_ssubset.mpr dx.many)
  apply r.power F.regular hv
  rwa [F.eval_at]

theorem anchor_prime (dx : Chart π L P (F.atSite τ) z J)
    (dy : Chart π K Q (F'.atSite τ) z J) (rx : Rotation π a L) (ry : Rotation π a K)
    (hx : F.OldSilent (τ a)) (hy : F'.OldSilent (τ a)) :
    Sites.TestPrime π (F.atSite τ) (F'.atSite τ) z J :=
  Or.inl ⟨Facets.anchor τ dx rx hx,Facets.anchor τ dy ry hy⟩

theorem fresh_prime (dx : Chart π L P (F.atSite τ) z J)
    (dy : Chart π K Q (F'.atSite τ) z J) (rx : Rotation π a P) (ry : Rotation π a Q)
    (hx : eval π (F.raw (τ a)) {z} ∈ multiples π 2 U)
    (hy : eval π (F'.raw (τ a)) {z} ∈ multiples π 2 U') :
    Sites.TestPrime π (F.atSite τ) (F'.atSite τ) z J := by
  refine Or.inr ⟨?_,?_,Facets.fresh τ dx rx hx,Facets.fresh τ dy ry hy⟩
  · simpa using (regular_functions (A := A) F.regular) 1
  · simpa using (regular_functions (A := A) F'.regular) 1

end QACorner
#print axioms QACorner.Facets.top_mod
#print axioms QACorner.anchor_prime
#print axioms QACorner.fresh_prime
