import Bridge.PrimeSupport
import Bridge.OrdinaryTransport
import Bridge.DetectionRational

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

namespace ECPoints.Global.Prime
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP (Orbit)
open Function Module Procyclic
open Detection (pi fieldEquiv)
open scoped Topology
attribute [local instance] factInterp

open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)

variable (e : Embeddings) {p : Nat.Primes} {K : IntermediateField ℚ ℂ} [NumberField K]
  {s t : Set Nat.Primes}
local notation "k" => ZMod p
local notation "T" => supQ t
local notation "S" => supQ s
local notation "R" => GKS T
local notation "J" => Detection.support K t

variable {U : Subgroup (GKS (supQ t))}
  (eq : GK K = U.comap (pi t))
  {X : Type} [MulAction (GKS (supQ t)) X] [Finite X] [Fintype t]
  (o : Orbit U X) (M : Marks t)

include eq in
theorem stabilizer_tests (fix : ∀ g, tateLine K p g = 1)
    (odd : 2 < p.val) (hp : p ∈ t) (clears : Idele.Clears K t)
    (W : Submodule k (Z (trivR k (GKS J))))
    (dim : finrank k W = Nat.card J + finrank ℚ K / 2)
    (detect : ∀ a : W, (∀ v : J, ∀ g, a.val.val (quotientLoc J (pointAt v.val) g) = 0) →
      a = 0) :
    PermutationTest.Tests (sites e M) o p := by
  let : MulAction.IsPretransitive (R) X := ⟨fun x y =>
    ⟨o.t y * (o.t x)⁻¹,by rw [mul_smul,o.inv_t,o.t_act]⟩⟩
  have hU : MulAction.stabilizer (R) o.pt = U := (Subgroup.ext o.mem).symm
  have size := Detection.card_action_even eq o.pt hU fix odd
  have count : PermutationTest.count (sites e M) X = Nat.card J :=
    Detection.orbit_count' eq o.pt hU e
  refine PermutationTest.tests (W := ↥W) (sites e M) o (fieldEquiv eq)
    (fun v : J => quotientLoc J (pointAt v.val)) ?_
    (fun v => continuous_loc e t v.val) (fun _ => continuous_quotientLoc _ _)
    (Detection.exact_of_local fix hp odd clears) W.subtype (by omega) detect

  intro v
  obtain ⟨σ,l,hl,h⟩ := Detection.field_site eq (pointAt v.val) (e v.val.resPrime) rfl
  exact ⟨⟨v.val.resPrime,v.property⟩,σ,(localGal Bottom _).subtype.comp l,
    continuous_subtype_val.comp hl,h⟩

variable {Q : Type} [Group Q] [Finite Q] (φ : GKS (supQ s) →* Q) (P : Sylow p Q)
  (lc : IsLocallyConstant φ) (sur : Surjective φ)
  (hp : p ∈ s)
  (hχ : φ.ker ≤ (character hp).ker)

local notation "X" => Q ⧸ (P : Subgroup Q)
local notation "U" => Subgroup.comap φ (P : Subgroup Q)

include lc sur hχ in
theorem exists_tests (odd : 2 < p.val) (fin : s.Finite) :
    ∃ t : Set Nat.Primes, t.Finite ∧ ∃ i : s ⊆ t, ∀ [Fintype t] (M : Marks t),
      let π := projection (includePlaces i)
      let := MulAction.compHom X (φ.comp π)
      PermutationTest.Tests (sites e M) (SylowPower.orbit (φ.comp π) P
        (lc.comp_continuous (projection_quotient _).continuous)
        (sur.comp (projection_quotient _).surjective)) p := by
  obtain ⟨K,hK,eq⟩ := Detection.exists_field (t := s) (U) (lc (P : Subgroup Q))
  have fix := Arithmetic.fixed φ P (Detection.away hp) hχ eq
  obtain ⟨t,ht,i,hp,clears,W,_,dim,detect⟩ := Detection.detected fix odd fin
  refine ⟨t,ht,i,?_⟩
  intro _ M
  let π := projection (includePlaces i)
  let := MulAction.compHom X (φ.comp π)
  exact stabilizer_tests e (Arithmetic.fixed_extended φ P eq i)
    (SylowPower.orbit (φ.comp π) P
      (lc.comp_continuous (projection_quotient _).continuous)
      (sur.comp (projection_quotient _).surjective)) M fix odd hp clears W dim detect

end ECPoints.Global.Prime

#print axioms ECPoints.Global.Prime.exists_tests
