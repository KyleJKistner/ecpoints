import Bridge.ProcyclicSamplingRetained
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.Field

/-!
# Real observation scales for the rational count bounds

The weights, predictions and moment estimates stay rational. A real
deviation threshold and a real scaling T are allowed without rounding
or an assumption that T is an integer.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts
open Selmer.Trials Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

variable {μ : Law Ω} {t : ℝ} {b y z u : ℚ} {P Q B : Ω → Prop}

theorem real_tail {X : Ω → ℚ} (r : Risk μ X u b) (ht : 0 ≤ t) :
    (μ.mass (fun g => t ≤ |((X g : ℝ) - u)|) : ℝ) * t^2 ≤ b := by
  have le : (sumLaw μ (fun g => (X g-u)^2) : ℝ) ≤ b := Rat.cast_le.mpr r
  refine le_trans ?_ le
  rw [Law.mass,sumLaw]
  push_cast
  rw [sum_mul]
  refine sum_le_sum fun g _ => ?_
  have pos : (0:ℝ) ≤ μ.weight g := by exact_mod_cast μ.nonneg g
  split
  · rename_i h
    apply mul_le_mul_of_nonneg_left _ pos
    simpa only [sq_abs] using pow_le_pow_left₀ ht h 2
  · rw [Rat.cast_zero,zero_mul]
    exact mul_nonneg pos (sq_nonneg _)

theorem joined_real (a : (μ.mass P : ℝ) * t^2 ≤ b) (d : (μ.mass Q : ℝ) * t^2 ≤ y)
    (h : ∀ g, B g → P g ∨ Q g) : (μ.mass B : ℝ) * t^2 ≤ ((b+y : ℚ) : ℝ) := by
  have le : (μ.mass B : ℝ) ≤ (μ.mass P : ℝ) + μ.mass Q := by exact_mod_cast μ.union h
  refine (mul_le_mul_of_nonneg_right le (sq_nonneg t)).trans ?_
  rw [add_mul,Rat.cast_add]
  exact add_le_add a d


variable {p : ℕ} {n₁ n₂ m : Ω → ℕ}

theorem Triple.real_bad (q : Triple μ p u n₁ n₂ m b) (ht : 0 ≤ t)
    (h : ∀ g, |(n₁ g : ℝ) - u| ≤ t → |(n₂ g : ℝ) - secondTarget p u| ≤ t →
      |(m g : ℝ) - selectedTarget u| ≤ t → ¬ B g) :
    (μ.mass B : ℝ) * t^2 ≤ b := by
  obtain ⟨b₁,b₂,b₃,le,h₁,h₂,h₃⟩ := q
  have h₁' : (μ.mass (fun g => t ≤ |(n₁ g : ℝ) - u|) : ℝ) * t^2 ≤ b₁ :=
    by simpa only [Rat.cast_natCast] using real_tail h₁ ht
  have h₂' : (μ.mass (fun g => t ≤ |(n₂ g : ℝ) - secondTarget p u|) : ℝ) * t^2 ≤ b₂ :=
    by simpa only [Rat.cast_natCast] using real_tail h₂ ht
  have h₃' : (μ.mass (fun g => t ≤ |(m g : ℝ) - selectedTarget u|) : ℝ) * t^2 ≤ b₃ :=
    by simpa only [Rat.cast_natCast] using real_tail h₃ ht
  refine le_trans ?_ (Rat.cast_le.mpr le)
  refine joined_real (joined_real (B := fun g => ¬ (|(n₁ g : ℝ) - u| ≤ t ∧
    |(n₂ g : ℝ) - secondTarget p u| ≤ t)) h₁' h₂' ?_) h₃' ?_
  · intro g hg
    by_cases ha : |(n₁ g : ℝ) - u| ≤ t
    · exact Or.inr (le_of_not_ge fun hb => hg ⟨ha,hb⟩)
    · exact Or.inl (le_of_not_ge ha)
  · intro g hg
    by_cases ha : |(n₁ g : ℝ) - u| ≤ t ∧ |(n₂ g : ℝ) - secondTarget p u| ≤ t
    · exact Or.inr (le_of_not_ge fun hb => h g ha.1 ha.2 hb hg)
    · exact Or.inl ha


end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.real_tail
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Triple.real_bad
