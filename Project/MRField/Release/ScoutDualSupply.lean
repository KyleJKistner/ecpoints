import MRField.Release.ScoutMoveSupport

/-!
# The rank of relaxed, strict-at-fixed dual cocycles

This is a lower bound on a concrete subspace of cocycles on the
Tate dual. The primes vary after the cost has been fixed.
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

variable [Algebra B K] [IsGalois B K] [Fintype Gal(K/B)]
    (alg : algebraMap B K = inc h)
    (ρ : Gal(K/B) →* H ≃ₗ[ZMod p] H)
    (q : GK B →* Gal(K/B)) (normal : q.ker = GKrel B K)
    (r : Gal(K/B) → GK B) (hr : RightInverse r q) (h₁ : r 1 = 1)
    (covers : ∀ g, GalLift (r g).val (g : K →+* K))

local notation "m" => Fintype.card Gal(K/B)

include fix hp hc hs nr alg normal hr h₁ covers in
theorem lower :
    ∃ C : ℕ, ∀ (P : Set (FinPlace B)) [Fintype P],
    (∀ v ∈ P, FinPlace.resPrime v ∉ s) →
    ∀ R : ∀ v : P, FinPlace.Above (algebraMap B K) v.val,
    ∃ (F : P → Gal(K/B)) (W : Submodule k (GK B → D)),
      (∀ v, IsArithFrobAt (𝓞 B) (F v) (R v).val.asIdeal) ∧
      usable h q ρ S₀ P W ∧
      ∑ v, finrank k (LinearMap.ker (difference ρ (F v))) ≤ finrank k W + C := by
  have lc : IsLocallyConstant q :=
    CFT.Char.locallyConstant_aux q (by rw [normal]; exact isOpen_GKrel)
  obtain ⟨T,ok⟩ := fixed_tests (M := D) h q normal fix (Detection.support_finite B hs)
  let C := m * (finrank k H * finrank k (Characters p V)) +
    m * m * finrank k H + T.card * finrank k H
  refine ⟨C,?_⟩
  intro P _ disj R
  have over (v : P) : (R v).val.relE (algebraMap B K) = 1 := by
    have hw : (R v).val.comap (inc h) = v.val := alg ▸ (R v).property
    exact (congrArg (fun i => (R v).val.relE i) alg).trans (nr _
      (not_above h _ hw (disj _ v.property)))
  obtain ⟨F,hF,A,b,inj,equiv,first⟩ :=
    supply ρ R fix hp (fun i => (r i).val) covers hc hs disj over
  let _ : ∀ v : P, AddCommGroup (Slot ρ (F v)) := fun v => Submodule.addCommGroup _
  let _ : AddCommGroup (Input ρ F) := Pi.addCommGroup
  let _ : AddCommGroup A := Submodule.addCommGroup A
  have changes_b : changes (Y := A) (U := support K s P) b r ρ := by
    intro y i x u v hv
    have ev : v = (covers i).pull u := Subtype.ext hv
    rw [ev]
    exact equiv y i x u
  obtain ⟨W,good,last⟩ := cut (Y := A) (U := support K s P) b h q normal r hr ρ fix lc T ok h₁
    (clear_of h alg nr P) inj changes_b
  refine ⟨F,W,hF,good,?_⟩
  unfold C
  omega

end MRScout.Residual
#print axioms MRScout.Residual.lower
