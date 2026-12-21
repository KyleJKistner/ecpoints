import Bridge.ProcyclicPrimeCount

/-!
# From a single conjugacy class to a stable rational prime event

Both counts are partitioned by the very same set of conjugacy classes.
The factor in the error is bounded by the degree of the field.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter Finset
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open Module

namespace ClassCount

variable {G : Type*} [Group G] [Fintype G] (R : G → Prop)

def classes := (univ.filter R).image ConjClasses.mk

theorem mem_classes (h : Stable R) (x : G) : ConjClasses.mk x ∈ classes R ↔ R x := by
  refine ⟨fun hx => ?_,fun hx => mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩⟩
  obtain ⟨y,hy,he⟩ := mem_image.mp hx
  obtain ⟨z,rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he)
  simpa only [inv_inv] using (h y z⁻¹).mpr (mem_filter.mp hy).2

theorem mass (h : Stable R) :
    portionOf R = ∑ c ∈ classes R, portionOf (fun x => ConjClasses.mk x = c) := by
  simp only [portionOf,Nat.card_eq_fintype_card,Fintype.card_subtype,← sum_div,← Nat.cast_sum]
  rw [sum_card_fiberwise_eq_card_filter]
  simp only [mem_classes R h]

variable (L : IntermediateField ℚ QB) [NumberField L] [IsGalois ℚ L]
    (Q : Gal(L/ℚ) → Prop) (t : ℝ)

theorem prime_count (h : Stable Q) :
    (frobeniusBelow L Q t).card =
      ∑ c ∈ classes Q, (frobeniusBelow L (fun x => ConjClasses.mk x = c) t).card := by
  let s := (rationalBelow t).filter (Unram L)
  have hs (P : Gal(L/ℚ) → Prop) :
      frobeniusBelow L P t = s.filter (fun q => P (atPrime L q)) := by
    exact (filter_filter _ _ _).symm
  simp_rw [hs]
  have hf := sum_card_fiberwise_eq_card_filter s (classes Q)
    (fun q => ConjClasses.mk (atPrime L q))
  refine Eq.trans ?_ (Eq.trans hf.symm ?_)
  · congr 1
    ext q
    simp only [Finset.mem_filter, mem_classes Q h]
  · refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    ext q
    simp only [Finset.mem_filter]

theorem event {D : ℕ} {err : ℝ} (he : 0 ≤ err)
    (hd : finrank ℚ L ≤ D) (h : Stable Q)
    (hclass : ∀ c : ConjClasses (Gal(L/ℚ)),
      PrimeError L (fun x => ConjClasses.mk x = c) t err) :
    PrimeError L Q t (D * err) := by
  have hcard : (classes Q).card ≤ D := by
    apply card_image_le.trans
    apply (card_filter_le _ _).trans
    rw [card_univ,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
    exact hd
  rw [PrimeError,prime_count L Q t h,mass Q h,Nat.cast_sum,mul_sum,← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := classes Q) (fun c _ => hclass c)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) he

end ClassCount
end ECPoints.Curve.Sampling.Moments.Counts.Harmonic
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.ClassCount.event
