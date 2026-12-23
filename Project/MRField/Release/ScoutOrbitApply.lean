import MRField.Release.ScoutPrimeOrbits

/-!
# Prescribe moving valuations and keep an equivariant family

The loss from lifting is bounded by the fixed character space,
the residual rank and the fixed splitting group alone.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh Arith.Idele
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Procyclic.Defect
open Selmer Selmer.Primitive Selmer.Bar Filter Topology Function Module
open Multiplicative NumberField
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {S U : Set (FinPlace K)} {s : Set Nat.Primes}
local notation "k" => ZMod p
local notation "π" => QuotientGroup.mk' (ramKernel U)
local notation "V" => Detection.support K s

variable {B : Type} [Field B] [NumberField B] [Algebra B K] [IsGalois B K]
  {P : Set (FinPlace B)}
  {H : Type} [AddCommGroup H] [Module (ZMod p) H]
  (ρ : Gal(K/B) →* H ≃ₗ[ZMod p] H)
  (R : ∀ v : P, FinPlace.Above (algebraMap B K) v.val)
  (fix : ∀ g, tateLine K p g = 1)
  (hp : (⟨p,Fact.out⟩ : Nat.Primes) ∈ s)
  (σ : Gal(K/B) → GQ) (covers : ∀ g, GalLift (σ g) (g : K →+* K))
local notation "Z" => support K s P
local notation "W" => (Z \ V : Set (FinPlace K))
local notation "X" => Characters p Z
open Orbits

def action (g : Gal(K/B)) : Module.End k (H →ₗ[k] X) :=
  act fix hp (fixed_in P) (e := g.toRingEquiv) (covers g)
    (support_stable g) (ρ g⁻¹).toLinearMap

def request (F : P → Gal(K/B)) : Input ρ F →ₗ[k] H →ₗ[k] (W → k) :=
  prescribe ρ F label (move R)

theorem compatible (F : P → Gal(K/B))
    (cyc : ∀ v (g : Gal(K/B)), g • (R v).val = (R v).val → g ∈ Subgroup.zpowers (F v))
    (g : Gal(K/B)) (z : H →ₗ[k] X) (y : Input ρ F)
    (eq : (Inertia.record p V Z).comp z = request (s := s) ρ R F y) :
    (Inertia.record p V Z).comp (action (P := P) ρ fix hp σ covers g z) =
      request (s := s) ρ R F y := by
  refine respects fix hp (fixed_in P) (e := g.toRingEquiv) (covers g)
    (support_stable g) (ρ g⁻¹).toLinearMap z _ (fun w => ?_) eq
  obtain ⟨v,ht,hs,hg⟩ := predecessor g w
  refine ⟨v,ht,fun x => ?_⟩
  exact transport_of_smul ρ F label (move R) (fun i => (R i).val)
    (fun w : W => w.val) y (move_spec R) cyc g v w hs hg x

variable [Fintype P] [Fintype Gal(K/B)] [FiniteDimensional (ZMod p) H]
  (hc : Clears K s) (hs : s.Finite)
  (disj : ∀ v ∈ P, (FinPlace.resPrime v) ∉ s)
  (nr : ∀ v, (R v).val.relE (algebraMap B K) = 1)

include fix hp hc hs disj nr in
theorem supply :
    ∃ F : P → Gal(K/B), (∀ v, IsArithFrobAt (𝓞 B) (F v) (R v).val.asIdeal) ∧
    ∃ (A : Submodule k (Input ρ F)) (b : A →ₗ[k] H →ₗ[k] X),
    Injective b ∧
    (∀ y g x u, (b y x).val (QuotientGroup.mk' (ramKernel Z) u) =
      (modCyc p (σ g)).val *
        (b y (ρ g⁻¹ x)).val (QuotientGroup.mk' (ramKernel Z) ((covers g).pull u))) ∧
    ∑ v, finrank k (LinearMap.ker (difference ρ (F v))) ≤ finrank k A +
      Fintype.card Gal(K/B) * (finrank k H * finrank k (Characters p V)) := by
  obtain ⟨F,hF⟩ := generators R nr
  have hP : P.Finite := Set.finite_coe_iff.mp inferInstance
  obtain ⟨A,b,hb,ha,cost⟩ := Inertia.equivariant_family (Y := Input ρ F) fix hp hc hs
    (support_finite (K := K) hs hP) (fixed_in P)
    (action (P := P) ρ fix hp σ covers) (request (s := s) ρ R F)
    (compatible ρ R fix hp σ covers F (fun v => (hF v).2))
  refine ⟨F,fun v => (hF v).1,A,b.comp A.subtype,?_,?_,?_⟩
  · intro y z e
    have eq : b y.val = b z.val := e
    apply Subtype.ext
    apply faithful ρ F label (move R) (label_surjective (K := K) disj)
    change request (s := s) ρ R F y.val = request (s := s) ρ R F z.val
    rw [← hb,← hb,eq]
  · intro y g x u
    have he : (action (P := P) ρ fix hp σ covers g (b y.val) x).val
        (QuotientGroup.mk' (ramKernel Z) u) =
        (b y.val x).val (QuotientGroup.mk' (ramKernel Z) u) := by rw [ha _ y.property]
    exact he.symm.trans (act_apply fix hp (fixed_in P) (e := g.toRingEquiv)
      (covers g) (support_stable g) (ρ g⁻¹).toLinearMap (b y.val) x u)
  · rwa [← dimension]

end MRScout.Residual
#print axioms MRScout.Residual.action
#print axioms MRScout.Residual.request
#print axioms MRScout.Residual.compatible
#print axioms MRScout.Residual.supply
