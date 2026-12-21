import Bridge.ProcyclicTiltAllRows
import Bridge.ProcyclicTiltTypes

/-!
# Type counts suffice for arbitrary deletions

Pay the unweighted total of the lost selected sites. Their inertia
orders may be distributed arbitrarily and chosen after seeing the mark.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ)
    (π : G →* Sampling.Cyclic p (d+1))

local notation "M" => Sampling.Cyclic p (d+1)

/-- The weighted debit is bounded by the number of missing candidates. -/
theorem lost {s : Subgroup G → ℝ} (t : List (Subgroup G))
    (active : ∀ D ∈ t, D ∈ Margin.active π)
    (sub : ∀ D ∈ Margin.active π, (t.count D : ℝ) ≤ s D) :
    (∑ D ∈ Margin.active π, Margin.weight π D * s D) -
        ((t.map (probability p d π)).sum : ℝ) ≤
      ∑ D ∈ Margin.active π, (s D - t.count D) := by
  rw [nominal_sum p d π t active,← sum_sub_distrib]
  refine sum_le_sum fun D hD => ?_
  have le : Margin.weight π D ≤ 1 := by
    rw [← probability_eq p d]
    exact_mod_cast (valid_probability p d π D).2
  rw [← mul_sub]
  exact mul_le_of_le_one_left (sub_nonneg.mpr (sub D hD)) le

variable {L I : Type} [Fintype I] (e : L ≃ (I → (Sampling.Cyclic p (d+1))))
    (C : I → Subgroup G) (hc : ∀ i, C i ∈ Margin.active π)
    (w : I → ℕ) (hw : ∀ i, w i ≤ 2)
    (c : ℕ) (t : List (Subgroup G))

def tally (C : I → Subgroup G) (w : I → ℕ) (D : Subgroup G) (j : ℕ) : ℝ :=
  (univ.filter fun i => w i = j ∧ C i = D).card


local notation "W" => schedule p d π e C hc w hw c t
local notation "G₀" => Margin.active π
local notation "λ₀" => Margin.weight π

theorem debit {u v s : Subgroup G → ℝ} {f : ℝ}
    (active : ∀ D ∈ t, D ∈ (G₀))
    (sub : ∀ D ∈ (G₀), (t.count D : ℝ) ≤ s D)
    (discard : ∑ D ∈ (G₀), (s D - t.count D) ≤ f)
    (first : ∀ D ∈ (G₀), tally C w D 1 + t.count D ≤ u D)
    (second : ∀ D ∈ (G₀), tally C w D 2 ≤ v D) :
    (W).amount 1 ≤ (∑ D ∈ (G₀), (λ₀) D * u D) -
        (∑ D ∈ (G₀), (λ₀) D * s D) + f ∧
    (W).amount 2 ≤ (∑ D ∈ (G₀), (λ₀) D * v D) ∧
    (∑ D ∈ (G₀), (λ₀) D * s D) - f ≤ ((W).t.sum : ℝ) := by
  have hl : (∑ D ∈ (G₀), (λ₀) D * s D) - ((W).t.sum : ℝ) ≤ f :=
    (lost p d π t active sub).trans discard
  have h₁ : (W).amount 1 + ((W).t.sum : ℝ) ≤ ∑ D ∈ (G₀), (λ₀) D * u D := by
    rw [outside_sum]
    change _ + ((t.map (probability p d π)).sum : ℝ) ≤ _
    rw [nominal_sum p d π t active,← sum_add_distrib]
    refine sum_le_sum fun D hD => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (first D hD) (Margin.weight_pos π D).le
  refine ⟨by linarith only [hl,h₁],?_,by linarith only [hl]⟩
  rw [outside_sum]
  exact sum_le_sum fun D hD => mul_le_mul_of_nonneg_left
    (second D hD) (Margin.weight_pos π D).le

/-- A mark's scalar certificate pays for every admissible selection and
every admissible exterior, including mark-dependent endpoint deletions. -/
theorem priced [Fintype L] {u v s : Subgroup G → ℝ} {a T f : ℝ}
    (certificate : Paid a T
      (∑ D ∈ (G₀), (λ₀) D * u D) (∑ D ∈ (G₀), (λ₀) D * v D)
      (∑ D ∈ (G₀), (λ₀) D * s D) f)
    (ha : 0 < a) (hT : 0 < T) (fixed : (c : ℝ) ≤ f)
    (active : ∀ D ∈ t, D ∈ (G₀))
    (sub : ∀ D ∈ (G₀), (t.count D : ℝ) ≤ s D)
    (discard : ∑ D ∈ (G₀), (s D - t.count D) ≤ f)
    (first : ∀ D ∈ (G₀), tally C w D 1 + t.count D ≤ u D)
    (second : ∀ D ∈ (G₀), tally C w D 2 ≤ v D) :
    ((W).factor : ℝ) < Real.exp (-(a/128*T)) ∧
    (W).load ≤ (W).credit ∧ Budget (W).t (W).cost := by
  obtain ⟨h₁,h₂,h₃⟩ := debit p d π e C hc w hw c t active sub discard first second
  exact certificate.all ha hT (W) fixed h₁
    (h₂.trans (le_add_of_nonneg_right ((Nat.cast_nonneg c).trans fixed))) h₃

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.lost
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.debit

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.priced
