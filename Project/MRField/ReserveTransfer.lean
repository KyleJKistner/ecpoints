import MRField.GridProbability

/-! # Extracting a fixed set of independent labels at a dense rank event -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 530000
namespace MRField.Sampling.Uniform
open Finset Function
open scoped Classical BigOperators
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  [∀ i, Nonempty (X i)] {Y : Type} [Fintype Y] [Nonempty Y] {V : Type}
  {P : (∀ i, X i) → Prop} {ε δ : ℝ}

theorem fix_labels (i : I) (read : (∀ j, X j) → X i → V) (val : Y → V)
    (L : (∀ i, X i) → V → Prop)
    (law : ∀ z, ∀ f : V → ℝ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      |(𝔼 w, f (read z w)) - 𝔼 y, f (val y)| ≤ δ)
    (hp : ε < prob P) (h : ∀ z w, P (update z i w) → L z (read z w)) :
    ∃ y, ε - δ < prob (fun z => L z (val y)) := by
  by_contra! bad
  have step (z : ∀ i, X i) :
      prob (fun w => P (update z i w)) ≤ prob (fun y => L z (val y)) + δ := by
    apply (prob_mono (h z)).trans
    have hb := (abs_le.mp (law z (fun v => if L z v then 1 else 0)
      (by intro v; split <;> simp))).2
    unfold prob
    exact (sub_le_iff_le_add'.mp hb)
  rw [prob_resample i] at hp
  refine hp.not_ge ((expect_le_expect (fun z _ => step z)).trans ?_)
  rw [expect_add_distrib,Fintype.expect_const]
  unfold prob
  rw [expect_comm]
  apply add_le_of_le_sub_right
  calc
    _ ≤ 𝔼 _ : Y, (ε - δ) := expect_le_expect (fun y _ => bad y)
    _ = _ := Fintype.expect_const _

theorem one_test {Ω D : Type} [Fintype Ω] [Fintype D]
    (E : D → Ω → Prop) {P : Ω → Prop} (hp : ε < prob P)
    (h : ∀ z, P z → ∃ d, E d z) {r : ℕ} (C : D → ℝ)
    (hc : ∑ d, C d ≤ ε * ((r : ℝ)+1)) :
    ∃ d, C d < prob (E d) * ((r : ℝ)+1) := by
  by_contra! hb
  have ht := (mul_lt_mul_of_pos_right (hp.trans_le (union E P h))
    (show 0 < (r : ℝ) + 1 by positivity))
  rw [sum_mul] at ht
  exact ht.not_ge ((sum_le_sum fun i _ => hb _).trans hc)

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.fix_labels
#print axioms MRField.Sampling.Uniform.one_test
