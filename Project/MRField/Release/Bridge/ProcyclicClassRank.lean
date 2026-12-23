import MRField.Release.Bridge.ProcyclicPresentation

/-!
# Finiteness of the defect and the kernel of scalar localization

A clearing support proves finiteness of the original divisor quotient.
Absolute local detection identifies the kernel of scalar localization
with the kernel of inflation, hence with this same presentation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5100
namespace ECPoints.Global.Procyclic.Defect
open OAI.NumberTheory.Transcendence Arith Arith.Idele
open Cyclic Module

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  (S : Set (FinPlace K)) {t : Set Nat.Primes}
  (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)

local notation "k" => ZMod p

variable (p) in
theorem class_finite (hs : S.Finite) : Finite (ClassMod p S) := by
  obtain ⟨t,ht,_,_,hc⟩ := clearing p hs
  have : Finite (Extra S t) := extra_finite S ht
  exact Finite.of_surjective _ (presentation_surjective p S ht hc)

variable (p) in
theorem class_rank_formula (ht : t.Finite) (hST : S ⊆ Detection.support K t)
    (hc : Clears K t) :
    classRank p S + finrank k (unitRelations p S t) = Nat.card (Extra S t) := by
  let := (extra_finite S ht).fintype
  have e := (presentation p S ht).finrank_range_add_finrank_ker
  rw [presentation_ker p S ht hST hc,LinearMap.range_eq_top.mpr
    (presentation_surjective p S ht hc),finrank_top,finrank_pi,← Nat.card_eq_fintype_card] at e
  exact e

theorem extra_card (ht : t.Finite) (hST : S ⊆ Detection.support K t) :
    Nat.card (Extra S t) + Nat.card S = Nat.card (Detection.support K t) :=
  Set.ncard_sdiff_add_ncard_of_subset hST (Detection.support_finite K ht)

theorem inflation_rank : finrank k (inflate S away).ker = classRank p S :=
  (classEquiv S away).finrank_eq.symm

theorem inflation_finite (hs : S.Finite) : Finite (inflate S away).ker := by
  have := class_finite p S hs
  exact Finite.of_surjective _ (classEquiv S away).surjective

theorem localization_ker (odd : 2 < p) :
    (tateLocalization S away).ker = (inflate S away).ker := by
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    apply supported_zero odd _ (inflate_supported S away x)
    intro v
    rw [← coordinate_inflation S away odd x v,h,Pi.zero_apply,map_zero]
  · intro h
    funext v
    apply (coordinate S away odd v).injective
    rw [coordinate_inflation,h,map_zero,Pi.zero_apply,map_zero]

def localization_equiv (odd : 2 < p) : ClassMod p S ≃ₗ[k] (tateLocalization S away).ker :=
  (classEquiv S away).trans (LinearEquiv.ofEq _ _ (localization_ker S away odd).symm)

end ECPoints.Global.Procyclic.Defect
#print axioms ECPoints.Global.Procyclic.Defect.class_finite
#print axioms ECPoints.Global.Procyclic.Defect.class_rank_formula
#print axioms ECPoints.Global.Procyclic.Defect.localization_equiv
