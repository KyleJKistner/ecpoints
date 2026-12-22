import Bridge.ProcyclicSamplingUniform
import Bridge.PowerLocalConditioning
import Selmer.Exposure

/-!
# Uniform redraw and the archive's trial law

The archive's next-draw identity applies to an arbitrary set of earlier
indices. Its conditional law is evaluated before removing failed histories.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ECPoints.Exclusion.Pair.Row
open ECPoints.Curve.Sampling.Moments
open ECPoints.PowerLocal.Conditioning
open Selmer Selmer.Trials Selmer.Exposure
open scoped Classical

variable {A : Type*} [Fintype A]


abbrev law (A : Type*) [Fintype A] : Law A := uniformOn fun _ : A => True

theorem mass (P : A → Prop) :
    (law A).mass P = (Nat.card (Subtype P) : ℚ) / Nat.card A := by
  rw [law,uniform_mass]
  simp only [true_and]
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => True.intro))]

theorem real_mass (P : A → Prop) :
    ((law A).mass P : ℝ) = prob P := by
  rw [mass,prob]
  push_cast
  rfl

theorem mean (P : A → Prop) :
    (law A).mass P = uniform (fun x => if P x then 1 else 0) := by
  rw [mass,uniform,weighted_card P,mul_one,Nat.card_eq_fintype_card (α := A)]

variable {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] {i : I} {S : Finset I}

theorem fresh (hi : i ∉ S) (H : (∀ i, X i) → Prop) (past : Past S H)
    (P : X i → Prop) :
    (law (∀ i, X i)).mass (fun x => H x ∧ P (x i)) =
      (law (∀ i, X i)).mass H * (law (X i)).mass P := by
  let F := fun (x : ∀ j, X j) (u : X i) => if H x ∧ P u then (1:ℚ) else 0
  have hp : Past S F := by
    intro x y h
    unfold F
    rw [past x y h]
  rw [mean,mean,mean,← uniform_mul]
  trans uniform (fun x => F x (x i))
  · apply congrArg uniform
    funext x
    by_cases h : H x ∧ P (x i) <;> simp [F, h]
  rw [next_draw hi F hp]
  apply congrArg uniform
  funext x
  by_cases h : H x
  · simp [F,h]
  · simp [F,h,uniform]
end ECPoints.Exclusion.Pair.Row

#print axioms ECPoints.Exclusion.Pair.Row.fresh
