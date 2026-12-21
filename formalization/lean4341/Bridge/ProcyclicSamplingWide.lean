import Bridge.ProcyclicSamplingTriple
import Bridge.PowerReplacementSlack

/-!
# The inside and outside effective counts at width two

The selected count and total count suffice to invoke Window.
For a single score test, use the number inside minus four times the
number outside, or use the less restrictive block comparison directly.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts
open Selmer.Trials Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

open ECPoints.PowerLocal.Replacement

variable {μ : Law Ω} {c : ℕ} {u t b x y : ℚ} {m n a : Ω → ℕ}

theorem wide_pair (inside : Risk μ (fun g => m g) (selectedTarget u) x)
    (outside : Risk μ (fun g => n g) (u / 20) y) (ht : 0 ≤ t) :
    μ.mass (fun g => ¬ (|(m g : ℚ) - selectedTarget u| ≤ t ∧
      |(n g : ℚ) - u / 20| ≤ t)) * t^2 ≤ x+y :=
  pair_bad inside outside ht fun _ hm hn h => h ⟨hm,hn⟩

theorem wide_window (all : Risk μ (fun g => a g) u x)
    (inside : Risk μ (fun g => m g) (selectedTarget u) y)
    (fixed : (c : ℚ) ≤ t) :
    μ.mass (fun g => ¬ Window u t c (a g) (m g)) * t^2 ≤ x+y := by
  refine pair_bad all inside ((Nat.cast_nonneg _).trans fixed) ?_
  intro g ha hm
  unfold selectedTarget at hm
  exact not_not.mpr ⟨fixed,by linarith only [(abs_le.mp ha).2],
    by linarith only [(abs_le.mp hm).1]⟩


theorem wide_initial (all : Risk μ (fun g => a g) u x)
    (inside : Risk μ (fun g => m g) (selectedTarget u) y)
    (fixed : (c : ℚ) ≤ t) (slack : 44*t ≤ 3*u) :
    μ.mass (fun g => m g < 2 * allowance c (a g) (m g)) * t^2 ≤ x+y :=
  (mul_le_mul_of_nonneg_right
    (μ.mono fun _ h w => not_lt.mpr (Window.paper_cut w slack) h)
    (sq_nonneg t)).trans (wide_window all inside fixed)

theorem wide_budget (all : Risk μ (fun g => a g) u x)
    (inside : Risk μ (fun g => m g) (selectedTarget u) y)
    (fixed : (c : ℚ) ≤ t) (slack : 1580*t ≤ 337*u) :
    μ.mass (fun g => (3 : ℚ)^(m g) < 2^allowance c (a g) (m g)) * t^2 ≤ x+y :=
  (mul_le_mul_of_nonneg_right
    (μ.mono fun _ h w => not_lt.mpr (Window.budget w slack) h)
    (sq_nonneg t)).trans (wide_window all inside fixed)

def balance (m n : ℕ) : ℚ := (m:ℚ) - 4*n
def margin (m n : ℕ) : ℚ := 19 * (m:ℚ) - 24*n

theorem wide_balance (q : Risk μ (fun g => balance (m g) (n g)) (3*u/4) b)
    (ht : 0 ≤ t) (room : 2 * (c : ℚ) + t ≤ 3*u/4) :
    μ.mass (fun g => m g < 2 * allowance c (m g + n g) (m g)) * t^2 ≤ b := by
  apply q.bad ht
  intro g hg
  rw [allowance,Nat.add_sub_cancel_left] at hg
  have le : (m g : ℚ) < 2 * ((c : ℚ) + 2 * n g) := by exact_mod_cast hg
  apply le_trans _ (neg_le_abs _)
  unfold balance
  linarith only [room,le]


theorem wide_margin (q : Risk μ (fun g => margin (m g) (n g)) (337*u/20) b)
    (ht : 0 ≤ t) (room : 12 * (c : ℚ) + t ≤ 337*u/20) :
    μ.mass (fun g => (3 : ℚ)^(m g) < 2^allowance c (m g + n g) (m g)) * t^2 ≤ b := by
  apply q.bad ht
  intro g hg
  have he : 19 * m g < 12 * allowance c (m g + n g) (m g) :=
    lt_of_not_ge fun h => not_lt.mpr (slack h) hg
  rw [allowance,Nat.add_sub_cancel_left] at he
  have le : 19 * (m g : ℚ) < 12 * ((c : ℚ) + 2 * n g) := by exact_mod_cast he
  apply le_trans _ (neg_le_abs _)
  unfold margin
  linarith only [room,le]

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.wide_pair
#print axioms ECPoints.Curve.Sampling.Moments.Counts.wide_window
#print axioms ECPoints.Curve.Sampling.Moments.Counts.wide_initial
#print axioms ECPoints.Curve.Sampling.Moments.Counts.wide_budget
#print axioms ECPoints.Curve.Sampling.Moments.Counts.wide_balance
#print axioms ECPoints.Curve.Sampling.Moments.Counts.wide_margin
