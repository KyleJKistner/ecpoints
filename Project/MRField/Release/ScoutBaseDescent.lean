import MRField.Release.ScoutBaseLaw

/-!
# Descent of the equivariant family

All terms live on the actual absolute groups. The section is merely
a normalized right inverse. The obstruction is tested on pairs of
elements of the fixed finite quotient.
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

variable (fix : ∀ g, tateLine K p g = 1) (lc : IsLocallyConstant q)

def changes : Prop :=
  ∀ y i x (u v : GK K), v.val = (r i).val⁻¹ * u.val * (r i).val →
    (b y x).val (π u) = tateLine B p (r i) * (b y (ρ i⁻¹ x)).val (π v)

include normal hr in
theorem equivariant (equiv : changes b r ρ) (i : Γ) (g : GK B) (hg : q g = 1) (y : Y) :
    sectionValue b (r i * g * (r i)⁻¹) y = dual q ρ (r i) (sectionValue b g y) := by
  have hn : q (r i * g * (r i)⁻¹) = 1 := by simp [hg]
  let u : GK K := ⟨_,under q normal hn⟩
  let v : GK K := ⟨_,under q normal hg⟩
  rw [sectionValue_on b _ (under q normal hn),sectionValue_on b _ (under q normal hg),dual,hr]
  apply LinearMap.ext
  intro x
  apply equiv y i x u v
  change g.val = (r i).val⁻¹ * ((r i).val * g.val * (r i).val⁻¹) * (r i).val
  group

include normal hr lc in
theorem lift_lc [FiniteDimensional k H] (y : Y) :
    IsLocallyConstant (Descent.lift q r (sectionValue b) y) := by
  let d : GK B → GK K := fun g => ⟨_,part_mem q normal r hr g⟩
  have e : Descent.lift q r (sectionValue b) y = (fun u => eval u (b y)) ∘ d :=
    funext fun g => sectionValue_on b _ (part_mem q normal r hr g) y
  have cp : Continuous (Descent.part q r) :=
    continuous_id.mul ((lc.comp r).continuous.inv)
  rw [e]
  exact (eval_lc _).comp_continuous ((continuous_subtype_val.comp cp).subtype_mk _)

include normal hr lc fix in
theorem result [FiniteDimensional k H] (equiv : changes b r ρ) {y : Y}
    (hy : y ∈ LinearMap.ker (Descent.obstruction r (sectionValue b))) :
    law q ρ (Descent.lift q r (sectionValue b) y) := by
  refine ⟨lift_lc b q normal r hr lc y,fun g t => ?_⟩
  have a := Descent.valid q r (sectionValue b) hr (fun i => dual q ρ (r i))
    (fun u v hu hv => sectionValue_add b u v (under q normal hu) (under q normal hv))
    (equivariant b q normal r hr ρ equiv) hy g t
  rw [dual_agree q normal ρ fix (hr (q g))] at a
  exact a

end MRScout.Residual
#print axioms MRScout.Residual.changes
#print axioms MRScout.Residual.equivariant
#print axioms MRScout.Residual.lift_lc
#print axioms MRScout.Residual.result
