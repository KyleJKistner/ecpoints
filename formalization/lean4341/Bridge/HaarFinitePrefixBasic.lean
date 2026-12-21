import Bridge.HaarFiniteJetRead
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Coefficient-ring data for a selected prefix

The old coefficient ring is finite over the residue field. Evaluation
at zero gives the residue homomorphism. Its kernel is the ideal generated
by the variables, and every product above the truncation degree vanishes.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 7500

namespace ECPoints.Conductor.HaarFinite.ReadRing

open MvPolynomial
open scoped Classical

variable (K Q : Type) [CommRing K] (e : ℕ)
local notation "C₀" => Poly K Q e
local notation "t" => variableAt K Q e
local notation "β" => base K Q e

theorem algebraMap_eq : algebraMap K (C₀) = (β) := rfl

/-- Induct over polynomials in the quotient without choosing representatives. -/
@[elab_as_elim]
theorem induction_on (x : C₀) {motive : C₀ → Prop}
    (constant : ∀ a, motive ((β) a))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (mul : ∀ a i, motive a → motive (a * (t) i)) : motive x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction f using MvPolynomial.induction_on with
  | C a => exact constant a
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | mul_X a i ha => rw [map_mul]; exact mul _ i ha

theorem variable_integral (i : Q) : IsIntegral K ((t) i) := by
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [pow_two, square]
  exact isIntegral_zero

theorem module_finite [Finite Q] : Module.Finite K (C₀) := by
  let S := Algebra.adjoin K (Set.range (t))
  have : Module.Finite K S := Algebra.finite_adjoin_of_finite_of_isIntegral
    (Set.finite_range _) (by rintro _ ⟨i, rfl⟩; exact variable_integral K Q e i)
  refine Module.Finite.of_surjective S.val.toLinearMap ?_
  intro x
  have hx : x ∈ S := by
    induction x using induction_on K Q e with
    | constant a => exact S.algebraMap_mem a
    | add a b ha hb => exact S.add_mem ha hb
    | mul a i ha => exact S.mul_mem ha (Algebra.subset_adjoin (Set.mem_range_self i))
  exact ⟨⟨x, hx⟩, rfl⟩

theorem finite [Finite K] [Finite Q] : Finite (C₀) := by
  let := module_finite K Q e
  exact Module.finite_of_finite K

def augmentation : Poly K Q e →ₐ[K] K where
  __ := lift (j := e) (RingHom.id K) (fun _ : Q => 0)
    (fun _ => zero_mul _) (by
      intro T hT
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hT)
      exact Finset.prod_eq_zero hq rfl)
  commutes' a := lift_base _ _ _ _ a

@[simp] theorem augmentation_base (a : K) : augmentation K Q e ((β) a) = a :=
  (augmentation K Q e).commutes a

@[simp] theorem augmentation_variable (i : Q) : augmentation K Q e ((t) i) = 0 :=
  eval₂Hom_X' (RingHom.id K) (fun _ : Q => 0) i

def maximal : Ideal (C₀) := RingHom.ker (augmentation K Q e).toRingHom

theorem mem_maximal (a : C₀) :
    a ∈ maximal K Q e ↔ augmentation K Q e a = 0 := Iff.rfl

theorem subtract_constant (a : C₀) :
    a - (β) (augmentation K Q e a) ∈ Ideal.span (Set.range (t)) := by
  induction a using induction_on K Q e with
  | constant c => rw [augmentation_base, sub_self]; exact Ideal.zero_mem _
  | add a b ha hb =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ ha hb
  | mul a i _ =>
    rw [map_mul, augmentation_variable, mul_zero, map_zero, sub_zero]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))

theorem maximal_eq : maximal K Q e = Ideal.span (Set.range (t)) := by
  apply le_antisymm
  · intro a ha
    have h := subtract_constant K Q e a
    rwa [(mem_maximal K Q e a).mp ha, map_zero, sub_zero] at h
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (mem_maximal K Q e _).mpr (augmentation_variable K Q e i)

end ECPoints.Conductor.HaarFinite.ReadRing

#print axioms ECPoints.Conductor.HaarFinite.ReadRing.module_finite
#print axioms ECPoints.Conductor.HaarFinite.ReadRing.finite
#print axioms ECPoints.Conductor.HaarFinite.ReadRing.maximal_eq
