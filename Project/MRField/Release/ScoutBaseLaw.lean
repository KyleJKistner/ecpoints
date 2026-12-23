import MRField.Release.ScoutReadDual

/-!
# A concrete Tate-dual action and a section of the splitting quotient

Act on a functional by precomposition with the inverse on H and
multiplication by the absolute Tate character. Representatives of
a finite quotient need not form a subgroup.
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

def dual (g : GK B) (m : D) : D :=
  tateLine B p g • m.comp (ρ (q g)⁻¹).toLinearMap

def law (z : GK B → D) : Prop :=
  IsLocallyConstant z ∧ ∀ g t, z (g*t) = z g + dual q ρ g (z t)

omit [NumberField K] in
include normal in
theorem over_one (u : GK K) : q (up u) = 1 := by
  rw [← MonoidHom.mem_ker,normal,mem_GKrel]
  exact u.property

omit [NumberField K] in
include normal in
theorem under {g : GK B} (hg : q g = 1) : g.val ∈ GK K := by
  rw [← mem_GKrel,← normal,MonoidHom.mem_ker,hg]

variable (fix : ∀ g, tateLine K p g = 1)

omit [NumberField K] in
include normal fix in
theorem dual_fixed (u : GK K) (m : D) : dual q ρ (up u) m = m := by
  have ht : tateLine B p (up u) = 1 := fix u
  rw [dual,ht,one_smul,over_one h q normal,inv_one,map_one]
  rfl

omit [NumberField K] in
include normal fix in
theorem left {z : GK B → D} (hz : law q ρ z) : on_left h z := by
  intro u t
  rw [hz.2,dual_fixed h q normal ρ fix]

omit [NumberField K] in
include normal fix in
theorem dual_agree {g t : GK B} (eq : q g = q t) (m : D) :
    dual q ρ g m = dual q ρ t m := by
  have hr₀ : q (g/t) = 1 := by rw [map_div,eq,div_self']
  have hm : (g / t).val ∈ GK K := under q normal hr₀
  have he : tateLine B p g = tateLine B p t := by
    have h₀ : tateLine B p (g * t⁻¹) = 1 := fix ⟨_,hm⟩
    have key := congrArg (fun a => a * tateLine B p t) h₀
    rwa [← map_mul,inv_mul_cancel_right,one_mul] at key
  rw [dual,dual,he,eq]

theorem normalized (onto : Surjective q) : ∃ r : Γ → GK B, RightInverse r q ∧ r 1 = 1 := by
  obtain ⟨a,ha⟩ := onto.hasRightInverse
  refine ⟨fun i => if i = 1 then 1 else a i,fun i => ?_,ite_eq_left rfl⟩
  by_cases hi : i = 1
  · simp [hi]
  · exact (congrArg q (ite_eq_right hi)).trans (ha i)

omit [NumberField K] in
include normal hr in
theorem part_mem (g : GK B) : (Descent.part q r g).val ∈ GK K :=
  under q normal (by rw [Descent.part,map_mul,map_inv,hr,mul_inv_cancel])

end MRScout.Residual
#print axioms MRScout.Residual.dual
#print axioms MRScout.Residual.law
#print axioms MRScout.Residual.over_one
#print axioms MRScout.Residual.under
#print axioms MRScout.Residual.dual_fixed
#print axioms MRScout.Residual.left
#print axioms MRScout.Residual.dual_agree
#print axioms MRScout.Residual.normalized
#print axioms MRScout.Residual.part_mem
