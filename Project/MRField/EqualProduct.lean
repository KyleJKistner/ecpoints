import MRField.BalancedFibres
import MRField.Disintegrate

/-!
# Equal multiplicity is preserved by independent products

The factor can be different for each direction. All formulas apply
before or after fixing any list of readings.
-/
noncomputable section
set_option autoImplicit false
namespace MRField.Sites
open Finset Sampling.Uniform
open scoped Classical BigOperators
variable {Ω X : Type} [Fintype Ω] [Fintype X] {f : Ω → X} {c ε : ℝ}

theorem EqualMass.point (h : EqualMass f c) (x : X) :
    (Nat.card {w // f w = x} : ℝ) = c := by
  rw [← count_true, h.total (fun u => if u = x then 1 else 0)]
  simp

theorem EqualMass.dense (h : EqualMass f c) {P : X → Prop} (hp : Dense ε P) :
    Dense ε (fun w => P (f w)) := by
  unfold Sampling.Uniform.Dense
  rw [← count_true, h.total (fun x => if P x then 1 else 0),
    count_true,Nat.card_eq_fintype_card (α := Ω),h.count,mul_left_comm,
    ← Nat.card_eq_fintype_card]
  exact mul_lt_mul_of_pos_left hp h.pos

variable {I : Type} [Fintype I] [DecidableEq I]
  {U Y : I → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (Y i)]
  {p : ∀ i, U i → Y i} {r : I → ℝ}

theorem EqualMass.pi (h : ∀ i, EqualMass (p i) (r i)) :
    EqualMass (fun (w : ∀ i, U i) i => p i (w i)) (∏ i, r i) := by
  refine ⟨prod_pos (fun i _ => (h i).pos), fun a => ?_⟩
  rw [← (splitReadings p).sum_comp (fun w => a (fun i => p i (w i))),
    Fintype.sum_sigma,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have e (w : ∀ i, {v // p i v = y i}) :
      (fun i => p i ((splitReadings p ⟨y,w⟩) i)) = y := funext fun i => (w i).prop
  simp only [e,sum_const,card_univ,nsmul_eq_mul,Fintype.card_pi,Nat.cast_prod]
  apply congrArg (· * a y)
  exact prod_congr rfl fun i _ => by rw [← Nat.card_eq_fintype_card,(h i).point]

end MRField.Sites
#print axioms MRField.Sites.EqualMass.pi
#print axioms MRField.Sites.EqualMass.dense
