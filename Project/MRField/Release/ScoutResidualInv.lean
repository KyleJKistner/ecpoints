import MRField.Release.ScoutResidualOff

/-!
# A linear invariant on raw local cochains

Extend the invariant arbitrarily as a linear functional. Only its
values on genuine cycles are used for arithmetic conclusions.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Filter Topology Function Module
open scoped Classical

variable {B : IntermediateField ℚ ℂ} [NumberField B] {p : ℕ} [Fact p.Prime]
    {H : Type} [AddCommGroup H] [Module (ZMod p) H]
    (a : GK B →* H ≃ₗ[ZMod p] H)
local notation "k" => ZMod p
local notation "D" => Dual k H
local notation "χ₀" => tateLine B p
local notation "id₀" => MonoidHom.id (GK B)

variable (v : Point) (odd : 2 < p)
local notation "G" => localGal B (Sigma.snd v)
local notation "π₁" => resK B (Sigma.snd v)
local notation "C₀" => completionConditions (K := B) (p := p) (Sigma.snd v)
local notation "ψ" => MonoidHom.comp (tateLine B p) (resK B (Sigma.snd v))

def project₂ (B : IntermediateField ℚ ℂ) (p : ℕ) [Fact p.Prime] (v : Point) :
    let R := cycles ((tateLine B p).comp (resK B v.2)) (𝓝)
    (localGal B v.2 → localGal B v.2 → ZMod p) →ₗ[ZMod p] R :=
  let R := cycles ((tateLine B p).comp (resK B v.2)) (𝓝)
  (R.subtype.exists_leftInverse_of_injective R.ker_subtype).choose

omit [NumberField B] in
theorem project_on (z : cycles ψ (𝓝)) : project₂ B p v z.val = z :=
  LinearMap.congr_fun (((cycles ψ (𝓝)).subtype.exists_leftInverse_of_injective
    (cycles ψ (𝓝)).ker_subtype).choose_spec) z

variable (B) in
def normalize : (G → G → k) →ₗ[k] k :=
  (invariant v.2 C₀ odd).toLinearMap.comp ((C₀).cls.comp (project₂ B p v))

theorem normalize_on (z : cycles ψ (𝓝)) :
    normalize B v odd z.val = invariant v.2 C₀ odd ((C₀).cls z) :=
  congrArg (fun u => invariant v.2 C₀ odd ((C₀).cls u)) (project_on v z)

theorem normalize_zero (z : cycles ψ (𝓝)) :
    normalize B v odd z.val = 0 ↔ ∃ b : G → k, LC₁ (𝓝) b ∧ s1 ψ b = z.val := by
  let f := invariant v.2 C₀ odd
  constructor
  · intro h
    apply ((C₀).cls_zero z).mp
    exact f.injective (((normalize_on v odd z).symm.trans h).trans (map_zero f).symm)
  · intro h
    exact (normalize_on v odd z).trans ((congrArg f (((C₀).cls_zero z).mpr h)).trans (map_zero f))

theorem normalize_boundary (b : G → k) (lb : LC₁ (𝓝) b) :
    normalize B v odd (s1 ψ b) = 0 :=
  (normalize_zero v odd ⟨_,(C₀).cob_mem b lb⟩).mpr ⟨b,lb,rfl⟩

theorem normalize_at (z : cycles χ₀ (𝓝)) :
    normalize B v odd (fun i j => z.val (π₁ i) (π₁ j)) =
      evaluate v.2 odd ((absoluteConditions B p).cls z) :=
  normalize_on v odd (pull π₁ (fun _ => (continuous_resK B v.2).continuousAt) χ₀ z)

end MRScout.Residual
#print axioms MRScout.Residual.project₂
#print axioms MRScout.Residual.project_on
#print axioms MRScout.Residual.normalize
#print axioms MRScout.Residual.normalize_on
#print axioms MRScout.Residual.normalize_zero
#print axioms MRScout.Residual.normalize_boundary
#print axioms MRScout.Residual.normalize_at
