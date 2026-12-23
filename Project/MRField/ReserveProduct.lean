import MRField.ReserveTransfer

/-! # Remove one position and replace its readings by an independent product -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 530000
namespace MRField.Sampling.Uniform
open Finset Function
open scoped Classical BigOperators
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  [∀ i, Nonempty (X i)] {Y : Type} [Fintype Y] [Nonempty Y] {V : Type}
  {P : (∀ i, X i) → Prop} {ε δ : ℝ}

theorem replace_rank {Z R T : Type} [Fintype Z] [Nonempty Z] [Fintype R] [Fintype T]
    (a : (Z × R) ≃ T) (read : Z → R → V) (labels : Y → V)
    (event : T → Prop) (L : Z → V → Prop)
    (law : ∀ z, ∀ f : V → ℝ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      |(𝔼 w, f (read z w)) - 𝔼 y, f (labels y)| ≤ δ)
    (he : 0 ≤ ε) (hp : Dense ε event) (h : ∀ z w, event (a (z,w)) → L z (read z w)) :
    Dense (ε - δ) (fun b : Z × Y => L b.1 (labels b.2)) := by
  have step (z : Z) :
      prob (fun w => event (a (z,w))) ≤ prob (fun y => L z (labels y)) + δ := by
    apply (prob_mono (h z)).trans
    exact sub_le_iff_le_add'.mp (abs_le.mp (law z
      (fun v => if L z v then 1 else 0) (by intro v; split <;> simp))).2
  have ht := (hp.transport a).prob_lt he
  have hh : ε - δ < prob (fun b : Z × Y => L b.1 (labels b.2)) := by
    unfold prob at ht ⊢
    rw [← univ_product_univ,expect_product] at ht ⊢
    apply sub_lt_iff_lt_add.mpr
    exact ht.trans_le ((expect_le_expect (fun z _ => step z)).trans_eq
      (by rw [expect_add_distrib,Fintype.expect_const];rfl))
  rw [uniform,lt_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hh
  rw [Dense,Nat.card_eq_fintype_card (α := Z × Y)]
  exact hh

def pairProduct (X : I → Type) (Y : Type) :
    (∀ i, X i × Y) ≃ (∀ i, X i) × (I → Y) where
  toFun z := (fun i => (z i).1,fun i => (z i).2)
  invFun z i := (z.1 i,z.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def restore (X : I → Type) (i : I) :
    ((∀ j : {j // j ≠ i}, X j.val) × X i) ≃ (∀ j, X j) :=
  (Equiv.prodComm _ _).trans (Equiv.piSplitAt i X).symm

omit [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem restored (i : I) (z : ∀ j : {j // j ≠ i}, X j.val) (w : X i)
    (u : {j // j ≠ i}) : restore X i (z,w) u.val = z u := by
  have ht := (Equiv.piSplitAt i X).apply_symm_apply (w,z)
  exact congrFun (congrArg Prod.snd ht) u

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.replace_rank
