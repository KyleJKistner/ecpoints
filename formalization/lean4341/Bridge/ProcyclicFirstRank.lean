import Bridge.ProcyclicUnitExact

/-!
# Scalar degree one at the original support

The extra-place valuation map has kernel exactly the original
character space, and cokernel the S-class group modulo p. The
rank calculation therefore keeps the class-group correction.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5300
namespace ECPoints.Global.Procyclic.Defect
open OAI.NumberTheory.Transcendence Arith Arith.LocalCoh
open Module

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  {S : Set (FinPlace K)} (fix : ∀ g, tateLine K p g = 1)
  (hs : S.Finite) (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)

local notation "k" => ZMod p

include fix hs

theorem first_finite : Finite (Characters p S) := by
  obtain ⟨t,ht,hp,hST,hc⟩ := clearing p hs
  have := large_finite fix hp hc ht
  exact Finite.of_injective _ (grow_injective hST p)

include away

theorem first_rank (odd : 2 < p) :
    finrank k (Characters p S) = Nat.card S + finrank ℚ K / 2 + classRank p S := by
  obtain ⟨t,ht,hp,hST,hc⟩ := clearing p hs
  have := large_finite fix hp hc ht
  have e := (read p S t).finrank_range_add_finrank_ker
  rw [read_range fix hp away hc,read_ker fix hp away hc hST,
    LinearMap.finrank_range_of_inj (grow_injective hST p),large_rank fix hp hc odd ht] at e
  have d := class_rank_formula p S ht hST hc
  have h := extra_card S ht hST
  omega

theorem first_card (odd : 2 < p) :
    Nat.card (Characters p S) = p^(Nat.card S + finrank ℚ K / 2 + classRank p S) := by
  have := first_finite fix hs
  rw [Module.natCard_eq_pow_finrank (K := k),Nat.card_zmod,first_rank fix hs away odd]

end ECPoints.Global.Procyclic.Defect
#print axioms ECPoints.Global.Procyclic.Defect.first_finite
#print axioms ECPoints.Global.Procyclic.Defect.first_rank
#print axioms ECPoints.Global.Procyclic.Defect.first_card
