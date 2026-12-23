import MRField.Release.ScoutSplitInertia

/-!
# Detect ramification with the unramified degree

The scalar statement uses the kernel of the existing degree symbol.
No general vector-valued local duality theorem is required.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open ECPoints.Global ECPoints.Global.Cyclic ECPoints.Global.LocalCyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization
open Filter Topology Function Module Multiplicative
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p ℓ : ℕ}
    [Fact p.Prime] [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "G" => localGal K ι
local notation "k" => ZMod p
local notation "ψ" => MonoidHom.comp (tateLine K p) (resK K ι)
local notation "v" => finPlace K ι
local notation "B" => base K p ι
local notation "Q" => (Qpbar ℓ)ˣ
local notation "M" => (Place.Completion (Place.fin (finPlace K ι)))ˣ
local notation "δ" => localDegreeMod K ι p

theorem degree_primitive (odd : 2 < p) (away : ¬ℓ ∣ p)
    (C : Conditions ψ (𝓝)) (f : G → k) (lc : IsLocallyConstant f)
    (cross : ∀ g t, f (g*t) = f g + ψ g * f t)
    (prim : ∃ b : G → k, LC₁ (𝓝) b ∧ s1 ψ b = fun g t => f g * (δ t).toAdd)
    (i : G) (hi : i.val ∈ inertia ℓ) : f i = 0 := by
  let z : Z (B).T := ⟨f,lc,fun g t => by rw [line_apply,cross,add_comm]⟩
  obtain ⟨a,rep⟩ := represents_all ι z
  have h : (degreeSymbol ι C a).toAdd = 0 := by
    rw [degreeSymbol,symbol_rep ι δ (degree_lc ι) C rep,cupClass,LinearMap.comp_apply,C.cls_zero]
    exact prim
  have ha : a ∈ (Cyclic.valuation p v).ker := by
    rw [← degreeSymbol_kernel ι C odd]
    exact h
  exact kills_inertia ι away rep ha i hi

end MRScout.Residual
#print axioms MRScout.Residual.degree_primitive
