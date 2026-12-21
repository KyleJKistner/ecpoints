import Bridge.ProcyclicTiltExponential

/-!
# Nominal width costs for one independent-label comparison
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open Selmer.Drift

structure Row (L : Type) where
  I : Type
  [places : Fintype I]
  M : Type
  [values : Fintype M]
  label : L ≃ (I → M)
  width : I → ℕ
  le : ∀ i, width i ≤ 2
  hit : I → M → Prop
  θ : I → ℚ
  nonneg : ∀ i, 0 ≤ θ i
  freq : ∀ i, (Fintype.card {y // hit i y} : ℚ) = Fintype.card M * θ i
  fixed : ℕ
  t : List ℚ
  valid : Valid t

attribute [instance] Row.places Row.values

namespace Row
variable {L : Type} (W : Row L)

def amount (d : ℕ) : ℝ := ∑ i, if W.width i = d then (W.θ i:ℝ) else 0

def cost (z : L) := base ^ height W.width W.hit W.fixed (W.label z)

def factor := multiplier W.width W.θ W.fixed W.t

def load : ℝ := (W.fixed:ℝ)/2 + W.amount 1 / 2 + 5 * W.amount 2 / 4

def credit : ℝ := 55 / 243 * (W.t.sum:ℝ)

theorem charge_eq : (∑ i, (bump W.width W.θ i : ℝ)) =
    W.amount 1 / 2 + 5 * W.amount 2 / 4 := by
  simp only [amount,sum_div,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h := W.le i
  have e : W.width i = 0 ∨ W.width i = 1 ∨ W.width i = 2 := by omega
  rcases e with h|h|h <;> norm_num [h,bump,base] <;> ring

theorem factor_le : (W.factor : ℝ) ≤ Real.exp (W.load - W.credit) := by
  have h := multiplier_le W.width W.θ W.valid W.fixed W.nonneg
  rw [W.charge_eq,← add_assoc] at h
  exact h

variable [Fintype L]

theorem budget (pay : W.load ≤ W.credit) : Budget W.t W.cost := by
  refine profile_budget W.width W.hit W.θ W.freq W.label W.fixed W.valid ?_
  have h := W.factor_le.trans (Real.exp_le_one_iff.mpr (sub_nonpos.mpr pay))
  exact_mod_cast h

end Row

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Row.charge_eq
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Row.factor_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Row.budget
