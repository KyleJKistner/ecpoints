import MRField.PrimalTest
import MRField.UniformSwap

/-!
# Pushing a near-uniform Frobenius record onto the unmarked choices

The number of possible failure rows, including the single dual row,
is exactly the cardinality of the primal coefficient group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5400
namespace MRScout.Residual.Samples
open MRChecks MRChecks.ScalarRows MRChecks.EvaluationLists MRField MRField.Detection Module
open scoped Classical BigOperators
variable {G D Z : Type} [Group G] [Group D] {φ : G →* D}
    {p d : ℕ} [Fact p.Prime] {S Y : Space p φ}
    (q : Lists (I := indices S) S Y d)
local notation "k" => ZMod p
local notation "χ₀" => MRField.Detection.tests S

theorem count (S : Space p φ) [Finite S.H] :
    Nat.card (Option (indices S)) = Nat.card S.H := by
  have : Module.Finite k S.H := Module.Finite.of_finite
  refine (Nat.card_congr (Equiv.optionSubtypeNe (0 : Functional S))).trans ?_
  change Nat.card (Dual k S.H) = Nat.card S.H
  rw [Module.natCard_eq_pow_finrank (K := k), Module.natCard_eq_pow_finrank (K := k) (V := S.H),
    Subspace.dual_finrank_eq]

abbrev outcomes (U : Set D) := FrobRecord.RowsOf χ₀ q (Packet.quotient χ₀ q U)

structure Sample [Fintype Z] (δ : ℝ) (good : Z → G → Prop) where
  Ω : Type
  [finite : Fintype Ω]
  [inhabited : Nonempty Ω]
  choice : Ω → Z
  frob : Ω → G
  respects_site : ∀ u, good (choice u) (frob u)
  U : Set D
  [target : Fintype (outcomes q U)]
  read : Ω → outcomes q U
  exact_read : ∀ u, (read u).val = Packet.down q (frob u)
  mass : ℝ
  balanced : Sites.EqualMass choice mass
  close : Packet.Close read δ

theorem bound [Fintype Z] [Finite S.H] {δ : ℝ} {good : Z → G → Prop}
    (sample : Sample q δ good)
    (indep : ∀ i, independent (value χ₀ q i) φ)
    (bad : Z → Prop)
    (step : ∀ z g, good z g → Function.Surjective (S.x g) →
       (∃ e, Y.x g e ≠ 0) → ¬ bad z) :
    MRField.Sampling.Uniform.prob bad ≤ Nat.card S.H / (p : ℝ)^d + δ := by
  have : Finite (Option (indices S)) := Nat.finite_of_card_ne_zero (by
    rw [count S]
    exact Nat.card_pos.ne')
  have : Finite (indices S) := Finite.of_injective some (fun _ _ e => Option.some.inj e)
  let _ := Fintype.ofFinite (indices S)
  let _ := sample.finite
  let _ := sample.inhabited
  let _ := sample.target
  rw [← count S,Nat.card_eq_fintype_card]
  exact Packet.exceptional χ₀ q sample.U sample.read sample.close sample.balanced
    indep tests_all sample.frob sample.exact_read bad (fun u => step _ _ (sample.respects_site u))

end MRScout.Residual.Samples
#print axioms MRScout.Residual.Samples.count
#print axioms MRScout.Residual.Samples.outcomes
#print axioms MRScout.Residual.Samples.Sample
#print axioms MRScout.Residual.Samples.bound
