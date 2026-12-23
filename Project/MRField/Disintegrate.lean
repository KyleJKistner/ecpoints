import MRField.UniformSwap
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Basic

/-!
# Choosing a positive-density conditional product

We use the actual sizes of the fibres. No lower bound on the
probability of a particular record is imposed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Sampling.Uniform
open Finset Function
open scoped Classical BigOperators
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  {Ω : Type} [Fintype Ω] {V : Type}


variable {Y : Type} {ε : ℝ}

theorem count_true (P : Ω → Prop) :
    (∑ w : Ω, if P w then (1:ℝ) else 0) = (Nat.card {w // P w} : ℝ) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,sum_boole]

def Dense (ε : ℝ) (P : Ω → Prop) :=
  ε * Nat.card Ω < (Nat.card {w // P w} : ℝ)

omit [Fintype Ω] in
theorem Dense.nonempty {P : Ω → Prop} (h : Dense ε P) (he : 0 ≤ ε) :
    ∃ w, P w := by
  have h₁ : 0 < (Nat.card {w // P w}:ℝ) :=
    lt_of_le_of_lt (mul_nonneg he (Nat.cast_nonneg _)) h
  obtain ⟨⟨w,hw⟩⟩ := (Nat.card_pos_iff.mp (Nat.cast_pos.mp h₁)).1
  exact ⟨w,hw⟩

theorem Dense.transport [Fintype Y] {P : Ω → Prop} (h : Dense ε P) (e : Y ≃ Ω) :
    Dense ε (fun y => P (e y)) := by
  rw [Dense,Nat.card_congr e,← count_true,e.sum_comp (fun w => if P w then (1:ℝ) else 0),
    count_true]
  exact h

omit [DecidableEq I] in
theorem Dense.choose {P : Ω → Prop} (h : Dense ε P) (e : (Σ i, X i) ≃ Ω) :
    ∃ i, Dense ε (fun x : X i => P (e ⟨i,x⟩)) := by
  have hh := h.transport e
  rw [Dense,← count_true,Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum,
    Fintype.sum_sigma,mul_sum] at hh
  by_contra! hn
  apply hh.not_ge
  refine sum_le_sum fun i _ => ?_
  rw [count_true,← Nat.card_eq_fintype_card]
  exact le_of_not_gt (hn i)

def readingFibre {D : I → Type} (p : ∀ i, X i → D i) (y : ∀ i, D i) :
    (∀ i, {x : X i // p i x = y i}) ≃
    {x : ∀ i, X i // (fun i => p i (x i)) = y} where
  toFun z := ⟨fun i => (z i).val,funext (fun i => (z i).prop)⟩
  invFun z i := ⟨z.val i,congrFun z.prop i⟩
  left_inv _ := rfl
  right_inv _ := rfl

def splitReadings {D : I → Type} (p : ∀ i, X i → D i) :
    (Σ y : ∀ i, D i, ∀ i, {x : X i // p i x = y i}) ≃ (∀ i, X i) :=
  (Equiv.sigmaCongrRight (readingFibre p)).trans
    (Equiv.sigmaFiberEquiv (fun (x : ∀ i, X i) i => p i (x i)))

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.Dense.choose
