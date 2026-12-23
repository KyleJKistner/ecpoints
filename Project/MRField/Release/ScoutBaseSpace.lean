import MRField.Release.ScoutBaseDescent
import MRField.Release.ScoutQuietDual

/-!
# The relaxed dual space over the base

Use actual cocycles. Injection on the splitting subgroup is stronger
than independence modulo coboundaries. The two linear cuts have costs
independent of the varying support.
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

variable {B : IntermediateField ℚ ℂ} (h : B ≤ K)
    {Γ : Type} [Group Γ] (q : GK B →* Γ) (normal : q.ker = GKrel B K)
    (r : Γ → GK B) (hr : RightInverse r q) (ρ : Γ →* H ≃ₗ[ZMod p] H)
local notation "up" => inclusion_GK h

variable [NumberField B] {fixed moving : Set (FinPlace B)}
  (fix : ∀ g, tateLine K p g = 1) (lc : IsLocallyConstant q)
  (T : Finset (GK B)) (ok : detects h fixed (Dual (ZMod p) H) T)

def usable (fixed moving : Set (FinPlace B)) (W : Submodule k (GK B → D)) : Prop :=
  FiniteDimensional k W ∧
  (∀ z ∈ W, law q ρ z) ∧
  (∀ z ∈ W, (∀ u : GK K, z (up u) = 0) → z = 0) ∧
  (∀ z ∈ W, ∀ v ∈ fixed, ∀ g ∈ decompGroup v, z g = 0) ∧
  (∀ z ∈ W, ∀ v ∉ fixed, v ∉ moving → ∀ g ∈ inertiaGroup v, z g = 0)

omit [NumberField K] in
include normal fix in
theorem no_boundary {W : Submodule k (GK B → D)}
    (good : usable h q ρ fixed moving W)
    (z : GK B → D) (hz : z ∈ W) (m : D) (eq : ∀ g, z g = dual q ρ g m - m) :
    z = 0 :=
  good.2.2.1 z hz (fun u => by rw [eq,dual_fixed h q normal ρ fix,sub_self])

variable [Fintype Γ] [FiniteDimensional (ZMod p) H] [FiniteDimensional (ZMod p) Y]
  (h₁ : r 1 = 1)
  (off : ∀ v ∉ fixed, v ∉ moving →
    (finPlace K (pointAt v)).relE (inc h) = 1 ∧ finPlace K (pointAt v) ∉ U)

include normal hr h₁ fix lc ok off in
theorem cut (inj : Injective b) (equiv : changes b r ρ) :
    ∃ W : Submodule k (GK B → D), usable h q ρ fixed moving W ∧
    finrank k Y ≤ finrank k W +
      Fintype.card Γ * Fintype.card Γ * finrank k H + T.card * finrank k H := by
  let A := LinearMap.ker (Descent.obstruction r (sectionValue b))
  let c := (Descent.lift q r (sectionValue b)).comp A.subtype
  have lawc (y : A) : law q ρ (c y) := result b q normal r hr ρ fix lc equiv y.property
  have eq (y : A) (u : GK K) : c y (up u) = eval u (b y.val) := by
    exact (Descent.restrict q r (sectionValue b) h₁ y.val (up u) (over_one h q normal u)).trans
      (sectionValue_incl b h u y.val)
  have zero (y : A) (hh : ∀ u, c y (up u) = 0) : y = 0 := by
    apply Subtype.ext
    apply inj
    rw [Submodule.coe_zero,map_zero]
    exact eval_faithful _ (fun u => (eq y u).symm.trans (hh u))
  let E := LinearMap.ker (inspect c T)
  let z := c.comp E.subtype
  have zi : Injective z := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    exact Subtype.ext (zero y.val (fun u => congrFun hy (up u)))
  refine ⟨LinearMap.range z,⟨inferInstance,?_,?_,?_,?_⟩,?_⟩
  · rintro _ ⟨y,rfl⟩
    exact lawc y.val
  · rintro _ ⟨y,rfl⟩ hh
    change c y.val = 0
    rw [zero y.val hh,map_zero]
  · rintro _ ⟨y,rfl⟩
    exact strict h c T ok (fun a => (lawc a).1)
      (fun a => left h q normal ρ fix (lawc a)) y.val y.property
  · rintro _ ⟨y,rfl⟩ v hv hm
    obtain ⟨nr,out⟩ := off v hv hm
    exact quiet h (pointAt v) (c y.val) (b y.val.val) (eq y.val) nr out
  · rw [LinearMap.finrank_range_of_inj zi]
    have loss₁ := Descent.cost r (sectionValue b)
    have loss₂ := reduction c T
    rw [Subspace.dual_finrank_eq] at loss₁ loss₂
    change finrank k Y ≤ finrank k A + _ at loss₁
    change finrank k A ≤ finrank k E + _ at loss₂
    omega

end MRScout.Residual
#print axioms MRScout.Residual.usable
#print axioms MRScout.Residual.no_boundary
#print axioms MRScout.Residual.cut
