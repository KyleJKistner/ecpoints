import MRField.LocalCount
import Mathlib.Data.Nat.Factorization.Defs

/-!
# The change of the local score

Measure all cardinalities by their p-exponents. No nontriviality of
a local condition or invariant subgroup is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace MRField.Isogeny.Kernel
open MRField
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
  {ρ : DiscreteAction G M} {D : AddMonoid.End M} {l b : ℕ}
  (N : Kernel ρ D l) (H : N.Subspace) (U : Set G)

def weight (p n : ℕ) : ℤ := n.factorization p

theorem weight_sum (p : ℕ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    weight p (x*y) = weight p x + weight p y := by
  simp [weight,Nat.factorization_mul hx hy]

theorem weight_pow {p : ℕ} (hp : p.Prime) (d : ℕ) : weight p (p^d) = d := by
  simp [weight,hp.factorization_pow]

def defect (p b : ℕ) : ℤ :=
  weight p (Nat.card (N.condition H U b)) - weight p (Nat.card H.H)

variable [Finite D.ker] (hs : Function.Surjective D)
include hs

theorem finite_parameter : Finite N.parameter.ker := by
  apply Nat.finite_of_card_ne_zero
  rw [N.param_card hs (LiftGap.finite_levels D l)]
  exact Nat.card_pos.ne'

theorem finite_space : Finite H.H := by
  have := N.finite_parameter hs
  exact Finite.of_injective (Set.inclusion H.killed) (Set.inclusion_injective _)

theorem counts_ne (b : ℕ) : counts N b U ≠ 0 := by
  have := N.finite_parameter hs
  have := LiftGap.finite_levels N.parameter b
  have : Finite (N.invariants U b) :=
    Finite.of_injective (Set.inclusion (show N.invariants U b ≤ level N.parameter b from
      inf_le_right)) (Set.inclusion_injective _)
  rw [← invariant_card]
  exact Nat.card_pos.ne'

theorem defect_eq (h : N.Enough U b) (p : ℕ) :
    N.defect H U p b = weight p (counts (N.extend H) b U) - weight p (counts N b U) := by
  have := N.finite_space H hs
  have pos : Nat.card H.H ≠ 0 := Nat.card_pos.ne'
  have ht := (N.extend H).counts_ne U hs b
  have hl := N.counts_ne U hs b
  have e := N.condition_size H U h
  have m := mul_ne_zero pos ht
  rw [← e] at m
  have he := congrArg (weight p) e
  rw [weight_sum _ hl (right_ne_zero_of_mul m),weight_sum _ pos ht] at he
  unfold defect
  omega

end MRField.Isogeny.Kernel
#print axioms MRField.Isogeny.Kernel.defect_eq
