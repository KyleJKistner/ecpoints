import MRField.Release.ScoutReadDual
import OAI.NumberTheory.Transcendence.Arith.CFT.FieldLocal

/-!
# Unramifiedness away from the fixed field and moving support

At any pointed prime whose ramification index upstairs is one, the
whole base inertia lifts to the same pointed inertia upstairs.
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

variable {H Y : Type} [AddCommGroup H] [Module (ZMod p) H]
    [AddCommGroup Y] [Module (ZMod p) Y]
    (b : Y →ₗ[ZMod p] H →ₗ[ZMod p] Characters p U)
local notation "D" => Dual k H
local notation "L" => (H →ₗ[k] Characters p U)

variable {B : IntermediateField ℚ ℂ} [NumberField B] (h : B ≤ K)
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)

theorem inertia_up (nr : (finPlace K ι).relE (inc h) = 1)
    {g : GK B} (hg : g ∈ inertiaAt B ι) :
    ∃ u : GK K, u ∈ inertiaAt K ι ∧ inclusion_GK h u = g := by
  obtain ⟨x,hx,rfl⟩ := hg
  have hm : resK B ι x ∈ GKrel B K :=
    (inertiaAt_le_GKrel_iff h ι).mpr nr ⟨x,hx,rfl⟩
  let t : localGal K ι := ⟨x.val,hm⟩
  exact ⟨resK K ι t,⟨t,hx,rfl⟩,rfl⟩

theorem quiet (z : GK B → D) (c : L)
    (eq : ∀ u, z (inclusion_GK h u) = eval u c)
    (nr : (finPlace K ι).relE (inc h) = 1) (out : finPlace K ι ∉ U) :
    ∀ g ∈ inertiaAt B ι, z g = 0 := by
  intro g hg
  obtain ⟨u,hu,rfl⟩ := inertia_up h ι nr hg
  have e : π u = 1 := (QuotientGroup.eq_one_iff _).mpr (inertiaAt_le_ramKernel U out hu)
  rw [eq]
  apply LinearMap.ext
  intro x
  change (c x).val (π u) = 0
  rw [e,value_one]

end MRScout.Residual
#print axioms MRScout.Residual.inertia_up
#print axioms MRScout.Residual.quiet
