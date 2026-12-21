import Bridge.ProcyclicSamplingAbelian

/-!
# A rational forecast at the retained nominal activity

The observable estimate uses only the nominal selected activity L
and already effective unselected counts. Its construction uses the
three simultaneous estimates to bound the discarded mass.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts
open Selmer.Trials Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

open ECPoints.Drift

def estimate (L : ℚ) := 20*L/19

variable {p n₁ n₂ m c : ℕ} {T α : ℝ} {L : ℚ}

theorem estimate_forecast (odd : 3 ≤ p) (ht : 0 < T) (pos : 0 < α)
    (fixed : (c : ℝ)/T ≤ α/200)
    (ok : Within p T α (α/200) n₁ n₂ m)
    (nom : near T (19*α/20) (α/200) L) :
    Forecast (estimate L) (estimate L/81) c n₁ n₂ m L := by
  have hp : (3:ℝ) ≤ p := by exact_mod_cast odd
  have de : (8:ℝ) ≤ (p:ℝ)^2 - 1 := by nlinarith
  have le := div_le_div_of_nonneg_left pos.le (by norm_num : (0:ℝ) < 8) de
  have c₀ := (div_le_iff₀ ht).mp fixed
  have a₁ := (div_le_iff₀ ht).mp (show (n₁:ℝ)/T ≤ α + α/200 from
    by linarith only [(abs_le.mp ok.1).2])
  have a₂ := (div_le_iff₀ ht).mp (show (n₂:ℝ)/T ≤ α/8 + α/200 from
    by linarith only [(abs_le.mp ok.2.1).2,le])
  have a₃ := (le_div_iff₀ ht).mp (show 19*α/20 - α/200 ≤ (m:ℝ)/T from
    by linarith only [(abs_le.mp ok.2.2).1])


  unfold near at nom
  have bl := (le_div_iff₀ ht).mp (show 19*α/20 - α/400 ≤ (L:ℝ)/T from
    by linarith only [(abs_le.mp nom).1])
  have bu := (div_le_iff₀ ht).mp (show (L:ℝ)/T ≤ 19*α/20 + α/400 from
    by linarith only [(abs_le.mp nom).2])
  have pp := mul_pos pos ht
  constructor
  · have h : (c:ℝ) ≤ (20*(L:ℝ)/19)/81 := by linarith only [c₀,bl,pp]
    unfold estimate
    exact_mod_cast h
  · have h : (n₁:ℝ) ≤ 20*(L:ℝ)/19 + (20*(L:ℝ)/19)/81 := by linarith only [a₁,bl,pp]
    unfold estimate
    exact_mod_cast h
  · have h : (n₂:ℝ) ≤ (20*(L:ℝ)/19)/8 + (20*(L:ℝ)/19)/81 := by linarith only [a₂,bl,pp]
    unfold estimate
    exact_mod_cast h
  · have h : 19*(20*(L:ℝ)/19)/20 - (20*(L:ℝ)/19)/81 ≤ m := by
      linarith only [a₃,bu,pp]
    unfold estimate
    exact_mod_cast h
  · have h : 19*(20*(L:ℝ)/19)/20 - (20*(L:ℝ)/19)/81 ≤ L := by
      linarith only [bl,pp]
    unfold estimate
    exact_mod_cast h

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.estimate_forecast
