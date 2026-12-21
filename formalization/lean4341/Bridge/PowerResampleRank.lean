import Bridge.PowerResampleCollapse

/-!
# Marked rows and rank tails

The index selects a row and fixes its label space. Only the retained
rows contribute to the moment. They need not exhaust the true sample,
and the cost of envelope errors is one-sided. The base of the moment
may be any rational number greater than one.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

namespace ECPoints.Resample
open Selmer.Support
open scoped Classical

structure RankModel where
  D : Type
  [finite : Fintype D]
  L : D → Type
  [places : ∀ d, Fintype (L d)]
  [possible : ∀ d, Nonempty (L d)]
  b : D → ℚ
  pos : ∀ d, 0 ≤ b d
  retain : D → Prop
  height : ∀ d, L d → ℕ

attribute [instance] RankModel.finite RankModel.places RankModel.possible

namespace RankModel
variable (M : RankModel)

def moment (r : ℚ) :=
  ∑ d, ∑ z : M.L d, if M.retain d then
    (M.b d / Fintype.card (M.L d)) * r ^ M.height d z else 0

theorem upper {r : ℚ} (hr : 1 ≤ r) (n : ℕ) :
    mass (flatWeight (L := M.L) M.b)
      (fun x => M.retain x.1 ∧ n ≤ M.height x.1 x.2) ≤ M.moment r / r^n := by
  have hp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  rw [le_div_iff₀ (pow_pos hp _),mass,Fintype.sum_sigma,Finset.sum_mul,moment]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases ha : M.retain d
  · have hn := div_nonneg (M.pos d) (Nat.cast_nonneg (α := ℚ) (Fintype.card (M.L d)))
    by_cases h : n ≤ M.height d z
    · simp only [ha,h,and_self,↓reduceIte,flatWeight,even]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr h) hn
    · simp only [ha,h,and_false,↓reduceIte,zero_mul]
      exact mul_nonneg hn (pow_pos hp _).le
  · simp [ha]

variable {ι : Type} [Fintype ι] (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i) (A : ι → RankModel)

/-- Disjoint rows with arbitrary nonnegative scaling, already in the
units of the original experiment. -/
def mixture : RankModel where
  D := Σ i, (A i).D
  L := fun d => (A d.1).L d.2
  b := fun d => w d.1 * (A d.1).b d.2
  pos := fun d => mul_nonneg (hw d.1) ((A d.1).pos d.2)
  retain := fun d => (A d.1).retain d.2
  height := fun d => (A d.1).height d.2

theorem mixture_moment (r : ℚ) :
    (mixture w hw A).moment r = ∑ i, w i * (A i).moment r := by
  change (∑ d : Σ i, (A i).D, ∑ z : (A d.1).L d.2, if (A d.1).retain d.2 then
    (w d.1 * (A d.1).b d.2 / Fintype.card ((A d.1).L d.2)) *
      r ^ (A d.1).height d.2 z else 0) = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [moment,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : (A i).retain d <;> simp [h,mul_div_assoc,mul_assoc]

theorem mixture_bound {r : ℚ} {c : ι → ℚ} (h : ∀ i, (A i).moment r ≤ c i) :
    (mixture w hw A).moment r ≤ ∑ i, w i * c i := by
  rw [mixture_moment]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

end RankModel
end ECPoints.Resample

#print axioms ECPoints.Resample.RankModel.upper
#print axioms ECPoints.Resample.RankModel.mixture_bound
