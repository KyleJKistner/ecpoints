import Bridge.PowerFrequencies

/-!
# A rational three-halves test on the archived width-one exposure

At height at least two the active multiplier is at most 37/48.
At the two bottom heights a constant of seven covers the overshoot.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open Selmer.Drift

def base : ℚ := 3/2

theorem one_le : 1 ≤ base := by norm_num [base]

theorem positive : 0 < base := zero_lt_one.trans_le one_le

def decay : List ℚ → ℚ
  | [] => 1
  | f :: t => (1 - 11*f/48) * decay t

theorem interval {t : List ℚ} (ht : Valid t) :
    0 ≤ decay t ∧ decay t ≤ 1 := by
  induction t with
  | nil => simp [decay]
  | cons f t ih =>
    obtain ⟨ha,hb⟩ := ht f (by simp)
    obtain ⟨hx,hy⟩ := ih (fun x he => ht x (List.mem_cons_of_mem _ he))
    rw [decay]
    exact ⟨mul_nonneg (by linarith) hx,
      (mul_le_of_le_one_left hx (by linarith)).trans hy⟩

theorem step (h : ℕ) (f a b : ℚ) (hf : 0 ≤ f)
    (lo : f ≤ a) (hi : a ≤ 25/16 * f) (a0 : 0 ≤ a) (b1 : b ≤ 1)
    (test : 2 ≤ h → b ≤ 1/8) :
    a * (b * base^(h+1) + (1-b) * base^(h-1)) + (1-a) * base^h ≤
      (1-11*f/48) * base^h + 11*f/48 * 7 := by
  have hb := mul_le_mul_of_nonneg_left b1 a0
  rcases h with _|h
  · norm_num [base]; linarith only [hf,hb,hi]
  rcases h with _|h
  · norm_num [base]; linarith only [hf,hb,hi]
  have t := test (by omega)
  have hn : 0 ≤ base^(h+1) := pow_nonneg positive.le _
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t hn) a0
  have he := mul_le_mul_of_nonneg_right lo hn
  simp only [Nat.add_sub_cancel,pow_succ] at ht he ⊢
  unfold base at ht he ⊢
  linarith only [ht,he,hf]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.one_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.positive
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.interval
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.step
