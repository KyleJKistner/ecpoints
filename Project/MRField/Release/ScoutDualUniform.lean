import MRField.Release.ScoutDualSupply

/-!
# A uniform one-sided substitute for the relaxed global dimension input

The splitting field contains the p-th roots of unity. The residual
action on H factors through its Galois group. Any original finite
exceptional set may be used. All constants and excluded primes are
chosen before the moving support.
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

variable {B : IntermediateField ℚ ℂ} [NumberField B] (h : B ≤ K)
    {H : Type} [AddCommGroup H] [Module (ZMod p) H] [FiniteDimensional (ZMod p) H]
    (fix : ∀ g, tateLine K p g = 1)
    (hp : (⟨p,Fact.out⟩ : Nat.Primes) ∈ s) (hc : Clears K s) (hs : s.Finite)
    (nr : ∀ w ∉ Detection.support K s, w.relE (inc h) = 1)
local notation "D" => Dual k H
local notation "S₀" => Detection.support B s
open Orbits

variable [(GKrel B K).Normal]

include fix in
theorem uniform {E : Set (FinPlace B)} (he : E.Finite) :
    letI := incAlg h
    ∀ ρ : Gal(K/B) →* H ≃ₗ[k] H,
    ∃ (s : Set Nat.Primes) (C : ℕ), s.Finite ∧ (⟨p,Fact.out⟩ : Nat.Primes) ∈ s ∧
      E ⊆ Detection.support B s ∧
      ∀ (P : Set (FinPlace B)) [Fintype P], (∀ v ∈ P, FinPlace.resPrime v ∉ s) →
      ∀ R : ∀ v : P, FinPlace.Above (inc h) v.val,
      ∃ (F : P → Gal(K/B)) (W : Submodule k (GK B → D)),
        (∀ v, IsArithFrobAt (𝓞 B) (F v) (R v).val.asIdeal) ∧
        usable h (restrictRel h) ρ (Detection.support B s) P W ∧
        ∑ v, finrank k (LinearMap.ker (difference ρ (F v))) ≤ finrank k W + C := by
  let _ := incAlg h
  let _ : IsGalois B K := galoisRel h
  let _ := Fintype.ofFinite Gal(K/B)
  intro ρ
  obtain ⟨s,hs,hp,hE,hc,nr⟩ := prepare p h he
  obtain ⟨r,hr,h₁⟩ := normalized (restrictRel h) (restrictRel_surjective h)
  have covers (g : Gal(K/B)) : GalLift (r g).val (g : K →+* K) := by
    have y := GalLift.restrictRel h (r g)
    rwa [hr] at y
  obtain ⟨C,e⟩ := lower h fix hp hc hs nr rfl ρ (restrictRel h)
    (ker_restrictRel h) r hr h₁ covers
  exact ⟨s,C,hs,hp,hE,e⟩

end MRScout.Residual
#print axioms MRScout.Residual.uniform
