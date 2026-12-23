import MRField.GridStep
import MRField.Collision

/-!
# A uniform lower bound for a monochromatic rectangle

The bound is independent of the individual finite set sizes.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Sampling.Uniform
open Finset Function
open scoped Classical BigOperators
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  {Ω : Type} [Fintype Ω] {V : Type}

variable {l : ℕ} [NeZero l] [∀ i, Nonempty (X i)]
  {P : (∀ i, X i) → Prop} {S : Finset I} {j : I}


def transpose (X : I → Type) (l : ℕ) : (Fin l → (∀ i, X i)) ≃ Grid X l where
  toFun z i k := z k i
  invFun z k i := z i k
  left_inv _ := rfl
  right_inv _ := rfl

theorem start (P : (∀ i, X i) → Prop) :
    prob (full (l := l) P ∅) = prob P := by
  rw [← prob_equiv (transpose X l)]
  have he : full P ∅ ∘ transpose X l = fun z => P (z 0) := by
    funext z
    have aux (a : I → Fin l) : corner ∅ (transpose X l z) a = z 0 := by
      funext i
      simp [corner,transpose]
    simp only [comp_apply,full,aux,forall_const]
  rw [he]
  exact prob_coord (X := fun _ : Fin l => ∀ i, X i) 0 P

theorem rectangles (P : (∀ i, X i) → Prop) (S : Finset I) :
    prob P ^ (l^S.card) ≤ prob (full (l := l) P S) := by
  induction S using Finset.induction_on with
  | empty => rw [card_empty,pow_zero,pow_one,start]
  | @insert j S h ih =>
    rw [card_insert_of_notMem h,pow_succ,pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (prob_nonneg P) _) ih l).trans (grow h)

def rectangle (P : (∀ i, X i) → Prop) (z : Grid X l) :=
  ∀ a : I → Fin l, P (fun i => z i (a i))

theorem mass (P : (∀ i, X i) → Prop) :
    prob P ^ (l ^ Fintype.card I) ≤ prob (rectangle (l := l) P) := by
  have he : full (l := l) P univ = rectangle P := by
    funext z
    have aux (a : I → Fin l) : corner univ z a = fun i => z i (a i) := by
      funext i; simp [corner]
    simp only [full,rectangle,aux]
  simpa only [he,card_univ] using rectangles (l := l) P univ

omit [NeZero l] in
theorem any_failure (P : ∀ i, (Fin l → X i) → Prop) (g : Grid X l → Prop)
    (hg : ∀ z, g z → ∃ i, P i (z i)) {a : ℝ}
    (ha : ∀ i, prob (P i) ≤ a) :
    prob g ≤ Fintype.card I * a := by
  refine (Uniform.union (fun i z => P i (z i)) g hg).trans ?_
  rw [← card_univ (α := I),← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ =>
    (prob_coord (X := fun i => Fin l → X i) i (P i)).trans_le (ha i)

theorem choose_color {Γ : Type} [Fintype Γ] [Nonempty Γ]
    {Q : Ω → Prop} {ε : ℝ} (h : ε < prob Q) (c : Ω → Γ) :
    ∃ v : Γ, ε / Fintype.card Γ < prob (fun w => Q w ∧ c w = v) := by
  have hs := Uniform.union (fun v w => Q w ∧ c w = v) Q (fun w hw => ⟨_,hw,rfl⟩)
  by_contra! hh
  apply h.not_ge
  refine hs.trans ((sum_le_sum fun v _ => hh v).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne']

theorem good_exists {Q R : Ω → Prop} (h : prob R < prob Q) :
    ∃ z, Q z ∧ ¬ R z := by
  by_contra! hh
  exact h.not_ge (prob_mono hh)

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.mass
