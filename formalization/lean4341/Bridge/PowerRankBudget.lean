import Bridge.PowerFrequencies

/-!
# A finite rank budget for the decreasing-order exposure

Use u = αT and an absolute tolerance δ on the counts. For any odd
prime, the nominal width-two count is at most u/8. The exposure
intervals retain nineteen twentieths of the width-one mass. The first
criterion yields the paper's bound 2L/5. The second permits larger
errors by using the checked finite-frequency contraction threshold.
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.Drift
open Selmer.Drift
open scoped Classical

/-- The observable part of the cut. The count n counts unselected
effective width-one places. No selected effectiveness appears here. -/
structure Observed (u δ : ℚ) (c n b : ℕ) (L : ℚ) : Prop where
  fixed : (c : ℚ) ≤ δ
  unselected : (n : ℚ) ≤ u / 20 + 2 * δ
  second : (b : ℚ) ≤ u / 8 + δ
  nominal : 19 * u / 20 - δ ≤ L

/-- Sufficient conditions in terms of all three effective counts.
They imply the observable estimate and need not be part of the history. -/
structure Forecast (u δ : ℚ) (c n₁ n₂ m : ℕ) (L : ℚ) : Prop where
  fixed : (c : ℚ) ≤ δ
  first : (n₁ : ℚ) ≤ u + δ
  second : (n₂ : ℚ) ≤ u / 8 + δ
  selected : 19 * u / 20 - δ ≤ (m : ℚ)
  nominal : 19 * u / 20 - δ ≤ L

variable {u δ L : ℚ} {c n b n₁ n₂ m h : ℕ}

theorem Forecast.observed (h : Forecast u δ c n₁ n₂ m L) (hm : m ≤ n₁) :
    Observed u δ c (n₁ - m) n₂ L := by
  refine ⟨h.fixed,?_,h.second,h.nominal⟩
  rw [Nat.cast_sub hm]
  linarith only [h.first,h.selected]

theorem Observed.total (f : Observed u δ c n b L)
    (rank : h ≤ c + n + 2 * b) : (h : ℚ) ≤ 3 * u / 10 + 5 * δ := by
  have e : (h : ℚ) ≤ c + (n : ℚ) + 2 * b := by exact_mod_cast rank
  linarith only [e,f.fixed,f.unselected,f.second]

theorem Observed.two_fifths (f : Observed u δ c n b L)
    (rank : h ≤ c + n + 2 * b) (slack : 135 * δ ≤ 2 * u) :
    5 * (h : ℚ) ≤ 2 * L := by
  linarith only [f.total rank,f.nominal,slack]

theorem Observed.budget (f : Observed u δ c n b L)
    (rank : h ≤ c + n + 2 * b) (slack : 2720 * δ ≤ 59 * u) :
    100 * (h : ℚ) ≤ 44 * L := by
  linarith only [f.total rank,f.nominal,slack]


theorem Forecast.of_frequencies (p : ℕ) (odd : 3 ≤ p) (pos : 0 ≤ u)
    (fixed : (c : ℚ) ≤ δ)
    (ha : |(n₁ : ℚ) - u| ≤ δ)
    (hb : |(n₂ : ℚ) - u / ((p : ℚ)^2 - 1)| ≤ δ)
    (hm : |(m : ℚ) - 19 * u / 20| ≤ δ)
    (hl : |L - 19 * u / 20| ≤ δ) :
    Forecast u δ c n₁ n₂ m L := by
  have hp : (3 : ℚ) ≤ p := by exact_mod_cast odd
  have den : (8 : ℚ) ≤ (p : ℚ)^2 - 1 := by nlinarith
  have le := div_le_div_of_nonneg_left pos (show (0 : ℚ) < 8 by norm_num) den
  exact ⟨fixed,by linarith only [(abs_le.mp ha).2],
    by linarith only [(abs_le.mp hb).2,le],by linarith only [(abs_le.mp hm).1],
    by linarith only [(abs_le.mp hl).1]⟩

variable {Ω : Type*} {S : Finset Ω} {r : Ω → ℕ} {good : Ω → Prop} {t : List ℚ}

theorem Observed.screened (f : Observed u δ c n b t.sum)
    (rank : h ≤ c + n + 2 * b) (slack : 2720 * δ ≤ 59 * u)
    (valid : Valid t) (law : Exposure r good (t.map lower) h S) :
    Screened r good S :=
  Screened.of_frequency_budget valid (f.budget rank slack) law

end ECPoints.Drift

#print axioms ECPoints.Drift.Forecast.of_frequencies
#print axioms ECPoints.Drift.Observed.two_fifths
#print axioms ECPoints.Drift.Observed.screened
