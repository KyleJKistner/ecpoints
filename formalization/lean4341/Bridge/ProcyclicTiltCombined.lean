import Bridge.ProcyclicTiltCells

/-!
# Unconditional width-one tail with deleted histories
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.Drift ECPoints.Resample
variable {B C D : Type} [Fintype B] [Fintype D] {L : D → Type}
    [∀ d, Fintype (L d)] [∀ d, Nonempty (L d)]
    (record : B → C) (r : ∀ d, Fibre (L d)) (b : D → ℚ)
    {e : Before r → B} {w : ℚ}
    (keep : Fits (old r) e (fun _ => w)) (R : B → Prop)
    (rank : B → ℕ) (good : B → Prop) (W : ∀ d, Row (L d))
    (pay : ∀ d, (W d).load ≤ (W d).credit) (pos : ∀ d, 0 ≤ b d)
    (history : ∀ x : Before r, ¬ R (e x) → ∃ h : ℕ,
      Exposure rank good ((W x.1).t.map lower) h (cell record (e x)) ∧
      base^h ≤ (W x.1).cost ((r x.1).read x.2))

include keep pay pos history in
theorem combined (hw : 0 ≤ w) (n : ℕ) :
    Selmer.Support.mass (fun _ => w) (fun y => n ≤ rank y) ≤
      (∑ d, b d) * (8 / base^n) + Selmer.Support.mass (fun _ => w) R +
      ((∑ _ : B, w) - ∑ x, old r x) + ECPoints.Resample.bill r b +
      Selmer.Support.mass (fun _ => w) (fun y => ¬ good y) := by
  have h := unconditional r b keep R (Ω := fun _ => B)
    (fun _ => rank) (fun _ => good) (cell record)
    (fun d => (W d).t) (fun d => (W d).cost) (fun d => (W d).budget (pay d))
    pos history (fun _ => hw) n
  rwa [total_cells record (fun z => n ≤ rank z) w,
    total_cells record (fun z => ¬good z) w] at h

include pay pos history in
theorem uniform_tail (fits : Fits (old r) e (fun _ => 1 / Fintype.card B)) (n : ℕ) :
    rate univ (fun y => n ≤ rank y) ≤
      (∑ d, b d) * (8 / base^n) + rate univ R +
      (1 - ∑ x, old r x) + ECPoints.Resample.bill r b +
      rate univ (fun y => ¬ good y) := by
  have h := combined record r b fits R rank good W pay pos history (by positivity) n
  have m : (∑ _ : B, (1 : ℚ) / Fintype.card B) ≤ 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact div_le_one_of_le₀ le_rfl (Nat.cast_nonneg _)
  rw [mass_uniform,mass_uniform,mass_uniform] at h
  linarith only [h,m]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.combined

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.uniform_tail
