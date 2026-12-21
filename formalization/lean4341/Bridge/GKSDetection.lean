import Bridge.GKSSupport
import Bridge.OrdinaryTransport
import Bridge.DetectionOrbits

/-!
# Arithmetic detection gives the two stabilizer tests

The auxiliary field need not be normal. Each retained place over it
supplies a scalar test through its chosen absolute embedding. The
local orbit count is taken over all places over each rational prime.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8500

namespace ECPoints.Global.Arithmetic
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP (Orbit)
open Function Module Procyclic
open Detection (pi fieldEquiv)
open scoped Topology
attribute [local instance] factInterp

abbrev Bottom := (⊥ : IntermediateField ℚ ℂ)
abbrev supQ := Detection.support Bottom

variable {p : Nat.Primes} {K : IntermediateField ℚ ℂ} [NumberField K]
  {s t : Set Nat.Primes}
local notation "k" => ZMod p
local notation "T" => supQ t
local notation "S" => supQ s
local notation "R" => GKS T
local notation "J" => Detection.support K t

variable {U : Subgroup (GKS (supQ t))}
  (eq : GK K = U.comap (pi t))
  {X : Type} [MulAction (GKS (supQ t)) X] [Finite X] [Fintype (supQ t)]
  (o : Orbit U X) (M : Marks (supQ t))

include eq in
theorem stabilizer_tests (fix : ∀ g, tateLine K p g = 1)
    (odd : 2 < p.val) (hp : p ∈ t) (clears : Idele.Clears K t)
    (W : Submodule k (Z (trivR k (GKS J))))
    (dim : finrank k W = Nat.card J + finrank ℚ K / 2)
    (detect : ∀ a : W, (∀ v : J, ∀ g, a.val.val (quotientLoc J (pointAt v.val) g) = 0) →
      a = 0) :
    PermutationTest.Tests (sites M) o p := by
  let : MulAction.IsPretransitive (R) X := ⟨fun x y =>
    ⟨o.t y * (o.t x)⁻¹,by rw [mul_smul,o.inv_t,o.t_act]⟩⟩
  have hU : MulAction.stabilizer (R) o.pt = U := (Subgroup.ext o.mem).symm
  have size := Detection.card_action_even eq o.pt hU fix odd
  have count : PermutationTest.count (sites M) X = Nat.card J :=
    Detection.orbit_count eq o.pt hU
  exact PermutationTest.tests (W := ↥W) (sites M) o (fieldEquiv eq)
    (fun v : J => quotientLoc J (pointAt v.val)) (Detection.field_place eq)
    (fun _ => continuous_quotientLoc _ _) (fun _ => continuous_quotientLoc _ _)
    (Detection.exact_of_local fix hp odd clears) W.subtype (by omega) detect

end ECPoints.Global.Arithmetic

#print axioms ECPoints.Global.Arithmetic.stabilizer_tests
