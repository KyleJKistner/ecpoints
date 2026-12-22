import Bridge.CommonHistoryInterval
import Bridge.PowerReplacementRational

/-!
# From rational conjugacy event estimates to complex tests
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.FrobeniusAverage
open Finset
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic


open ECPoints.Exclusion.PrimeIdeals

variable {L I : Type*} [Group L] [Fintype L]
    (s : Finset I) (fr : I → L) (μ : ℝ) (f : L → ℂ)

def discrepancy (z : ℂ) : ℝ :=
  ∑ x ∈ univ.filter (fun x => f x = z), weight s fr μ x

omit [Group L] in
theorem lump :
    ∑ z ∈ univ.image f, discrepancy s fr μ f z • z =
      ∑ i ∈ s, f (fr i) - μ * mean f := by
  have h (z : ℂ) :
      discrepancy s fr μ f z • z =
      ∑ x ∈ univ.filter (fun x => f x = z), weight s fr μ x • f x := by
    rw [discrepancy,Finset.sum_smul]
    exact sum_congr rfl fun x h => congrArg ((weight s fr μ x) • ·) (mem_filter.mp h).2.symm
  simp_rw [h]
  rw [Finset.sum_fiberwise_of_maps_to (fun i => Finset.mem_image_of_mem f),weighted_sum]
  simp only [mean,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_natCast]
  ring

variable {e : ℝ}
    (he : ∀ R : L → Prop, Stable R → Generators R →
      |((s.filter fun q => R (fr q)).card:ℝ) - μ * portionOf R| ≤ e)
    (hs : ∀ x y, f (y⁻¹*x*y) = f x)
    (hg : ∀ x y, Subgroup.zpowers x = Subgroup.zpowers y → f x = f y)

include he hs hg in
theorem lump_test (R : ℂ → Prop) :
    |∑ z ∈ (univ.image f).filter R, discrepancy s fr μ f z| ≤ e := by
  let P (x : L) := R (f x)
  have h : Stable P := fun x y => by simp only [P,hs]
  have j : Generators P := fun x y e => by simp only [P,hg x y e]
  unfold discrepancy
  rw [Finset.sum_fiberwise_eq_sum_filter]
  have eq : univ.filter (fun x => f x ∈ (univ.image f).filter R) = univ.filter P := by
    ext x
    simp [P]
  rw [eq]
  let w (x : L) : ℝ := if P x then 1 else 0
  have H : ∑ x ∈ univ.filter P, weight s fr μ x = ∑ x, weight s fr μ x • w x := by
    simp [sum_filter,w]
  rw [H,weighted_sum]
  change |(∑ i ∈ s, if P (fr i) then (1:ℝ) else 0) -
    (μ / Nat.card L) * (∑ x : L, if P x then (1:ℝ) else 0)| ≤ e
  rw [← sum_filter,← sum_filter,sum_const,sum_const]
  simp only [nsmul_eq_mul,mul_one]
  rw [div_mul_eq_mul_div,mul_div_assoc]
  simpa [portionOf,Nat.card_eq_fintype_card,Fintype.card_subtype] using he P h j


include he hs hg in
theorem rational_functional {B : ℝ} (hB : 0 ≤ B) (bound : ∀ x, ‖f x‖ ≤ B) :
    ‖∑ i ∈ s, f (fr i) - μ * mean f‖ ≤ 2 * B * e := by
  rw [← lump]
  let w := discrepancy s fr μ f
  have vp := lump_test s fr μ f he hs hg (fun z => 0 ≤ w z)
  have vn := lump_test s fr μ f he hs hg (fun z => w z < 0)
  have ht : (∑ z ∈ univ.image f, |w z|) ≤ 2*e := by
    have h (z : ℂ) : |w z| =
        (if 0 ≤ w z then w z else 0) - (if w z < 0 then w z else 0) := by
      rcases le_or_gt 0 (w z) with h | h
      · simp [h,not_lt.mpr h,abs_of_nonneg h]
      · simp [h,not_le.mpr h,abs_of_neg h]
    simp_rw [h,Finset.sum_sub_distrib]
    rw [← sum_filter,← sum_filter]
    exact sub_le_iff_le_add.mpr (by
      apply (abs_le.mp vp).2.trans
      change e ≤ _ + ∑ z ∈ (univ.image f).filter (fun z => w z < 0), w z
      have j := (abs_le.mp vn).1
      unfold w
      linarith)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ z ∈ univ.image f, |w z| * B := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (bound x) (abs_nonneg _)
    _ = (∑ z ∈ univ.image f, |w z|) * B := (Finset.sum_mul ..).symm
    _ ≤ 2*e*B := mul_le_mul_of_nonneg_right ht hB
    _ = _ := by ring

#print axioms rational_functional

end ECPoints.Conductor.HaarFinite.FrobeniusAverage
