import MRField.Release.ScoutLocalList

/-!
# Killing the fixed localizations costs bounded dimension

Use the same finite set of evaluations for every moving support.
This argument tests actual cocycles, even at the places above p.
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
  {M : Type} [AddCommGroup M] [Module (ZMod p) M]
  {Γ : Type} [Group Γ] (q : GK B →* Γ) (normal : q.ker = GKrel B K)
local notation "lift₀" => inclusion_GK h

variable [Finite Γ] (fix : ∀ g, tateLine K p g = 1)

def detects (D : Set (FinPlace B)) (M : Type) [AddCommGroup M] (T : Finset (GK B)) : Prop :=
  ∀ z : GK B → M, IsLocallyConstant z → on_left h z → (∀ t ∈ T, z t = 0) →
    ∀ v ∈ D, ∀ g ∈ decompGroup v, z g = 0

include normal fix in
theorem fixed_tests {D : Set (FinPlace B)} (hd : D.Finite) :
    ∃ T : Finset (GK B), detects h D M T := by
  have := hd.fintype
  choose L hL using fun v : D => place_tests (M := M) h q normal fix (pointAt v.val)
  refine ⟨Finset.univ.biUnion L,fun z lc add zero v hv => ?_⟩
  exact hL ⟨v,hv⟩ z lc add (fun t ht => zero t (Finset.mem_biUnion.mpr
    ⟨⟨v,hv⟩,Finset.mem_univ _,ht⟩))

open LinearMap
variable {Y : Type} [AddCommGroup Y] [Module (ZMod p) Y]
  (b : Y →ₗ[ZMod p] (GK B → M)) (T : Finset (GK B))

def inspect : Y →ₗ[k] (T → M) where
  toFun y t := b y t.val
  map_add' y z := funext fun t => congrFun (map_add b y z) t.val
  map_smul' c y := funext fun t => congrFun (map_smul b c y) t.val

omit [NumberField K] [NumberField B] in
theorem reduction [FiniteDimensional k Y] [FiniteDimensional k M] :
    finrank k Y ≤ finrank k (ker (inspect b T)) + T.card * finrank k M := by
  have h₀ := (inspect b T).finrank_range_add_finrank_ker
  have h₁ := Submodule.finrank_le (range (inspect b T))
  rw [Module.finrank_pi_fintype] at h₁
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_coe] at h₁
  omega

omit [NumberField K] in
theorem strict {D : Set (FinPlace B)} (ok : detects h D M T)
    (lc : ∀ y, IsLocallyConstant (b y)) (add : ∀ y, on_left h (b y))
    (y : Y) (hy : y ∈ ker (inspect b T)) :
    ∀ v ∈ D, ∀ g ∈ decompGroup v, b y g = 0 :=
  ok (b y) (lc y) (add y)
    (fun t ht => congrFun (mem_ker.mp hy) ⟨t,ht⟩)

end MRScout.Residual
#print axioms MRScout.Residual.detects
#print axioms MRScout.Residual.fixed_tests
#print axioms MRScout.Residual.inspect
#print axioms MRScout.Residual.reduction
#print axioms MRScout.Residual.strict
