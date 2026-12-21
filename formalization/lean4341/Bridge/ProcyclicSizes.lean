import Bridge.ProcyclicOrdinary
import Bridge.CyclicExact

/-!
# Scalar counts at fixed support

The degree-two count on the restricted Tate line now uses the proved
descent theorem. If the base field contains the p-th roots of unity,
transport both counts to any presentation of its restricted group.
The class defect occurs once in both exponents and cancels.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5400
namespace ECPoints.Global.Procyclic.Defect
open OAI.NumberTheory.Transcendence Arith Arith.LocalCoh
open Selmer.ScalarRealization Cyclic Module

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  (S : Set (FinPlace K)) (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)
  (odd : 2 < p) (hs : S.Finite)

local notation "k" => ZMod p

theorem quotient_fixed (fix : ∀ g, tateLine K p g = 1) :
    ∀ g, quotientTate S p away g = 1 := by
  intro g
  obtain ⟨i,rfl⟩ := QuotientGroup.mk'_surjective (ramKernel S) g
  exact fix i

include odd hs

/-- The Tate kernel calculation and the hyperplane, without any
hypothesis that the Tate line is trivial. -/
theorem tate_second_rank :
    finrank k (quotientConditions S away).H2 = Nat.card S - 1 + classRank p S := by
  let := hs.fintype
  exact second_rank S away odd (restricted_descent S away odd hs)

theorem tate_second_card :
    Nat.card (quotientConditions S away).H2 = p^(Nat.card S - 1 + classRank p S) := by
  let := hs.fintype
  exact second_card S away odd (restricted_descent S away odd hs)

variable {U : Type} [Group U] [TopologicalSpace U] (fix : ∀ g, tateLine K p g = 1)
  (e : GKS S ≃ₜ* U)
include fix away e

theorem ordinary_counts :
    Nat.card (Z (trivR k U)) = p^(Nat.card S + finrank ℚ K / 2 + classRank p S) ∧
    Nat.card (H (trivR k U)) = p^(Nat.card S - 1 + classRank p S) :=
  ⟨(Nat.card_congr (oneEquiv e k).symm.toEquiv).trans (first_card fix hs away odd),
    (Nat.card_congr (twoEquiv e (quotientConditions S away)
      (quotient_fixed S away fix)).symm.toEquiv).trans (tate_second_card S away odd hs)⟩

/-- The two exponents differ by the number of complex places plus one. -/
theorem sizes :
    ∃ a r : ℕ, finrank ℚ K = 2*r ∧
      Nat.card (Z (trivR k U)) = p^(a+r+1) ∧ Nat.card (H (trivR k U)) = p^a := by
  obtain ⟨h1,h2⟩ := ordinary_counts S away odd hs fix e
  have deg := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [Detection.real_zero fix odd] at deg
  let := hs.fintype
  have ns := total_rank S away
  refine ⟨Nat.card S - 1 + classRank p S,finrank ℚ K / 2,by omega,?_,h2⟩
  rw [h1]
  exact congrArg (fun n : ℕ => p^n) (by omega)

end ECPoints.Global.Procyclic.Defect
#print axioms ECPoints.Global.Procyclic.Defect.tate_second_rank
#print axioms ECPoints.Global.Procyclic.Defect.sizes
