import MRField.Release.ScoutDualClasses
import MRChecks.Inflation

/-!
# Feed the actual dual cocycles to the scalar sampling library

Use the given source group for the row readings. This allows the
same quotient and the same lifts as in the primal sample.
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

variable {B : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime]
    {H : Type} [AddCommGroup H] [Module (ZMod p) H]
    (a : GK B →* H ≃ₗ[ZMod p] H)
local notation "k" => ZMod p
local notation "D" => Dual k H
local notation "χ₀" => tateLine B p
local notation "id₀" => MonoidHom.id (GK B)

open MRChecks MRChecks.ScalarRows
variable {Γ Δ : Type} [Group Γ] [Group Δ] (r : Γ →* GK B)
    (φ : Γ →* Δ) (fixed : ∀ g ∈ φ.ker, a (r g) = 1)
    (triv : ∀ g ∈ φ.ker, tateLine B p (r g) = 1)
    (W : Submodule (ZMod p) (GK B → Dual (ZMod p) H))
    (fd : FiniteDimensional (ZMod p) W)
    (cross : ∀ y ∈ W, law (MonoidHom.id (GK B)) a y)

def dual_step (g : Γ) : Module.End k D where
  toFun := dual id₀ a (r g)
  map_add' x y := by rw [dual,dual,dual,LinearMap.add_comp,smul_add]
  map_smul' c x := by
    rw [dual,dual,LinearMap.smul_comp,RingHom.id_apply,smul_comm]

theorem dual_step_prod (g t : Γ) (x : D) :
    dual_step a r g (dual_step a r t x) = dual_step a r (g*t) x := by
  apply LinearMap.ext
  intro z
  change dual id₀ a (r g) (dual id₀ a (r t) x) z = dual id₀ a (r (g*t)) x z
  simp only [dual,MonoidHom.id_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearEquiv.coe_coe,map_mul,mul_inv_rev,LinearEquiv.mul_apply,mul_smul]

include fixed triv in
theorem dual_step_fixed (g : Γ) (hg : g ∈ φ.ker) (x : D) :
    dual_step a r g x = x := by
  change dual id₀ a (r g) x = x
  rw [dual,MonoidHom.id_apply,triv _ hg,one_smul,map_inv a,fixed _ hg,inv_one]
  rfl

def readers : Space p φ where
  H := D
  E := W
  av := inferInstance
  ae := inferInstance
  mv := inferInstance
  me := inferInstance
  fe := fd
  ρ := dual_step a r
  prod := dual_step_prod a r
  fixed := dual_step_fixed a r φ fixed triv
  x g := (LinearMap.proj (r g)).comp W.subtype
  cocycle g t e := (congrArg e.val (map_mul r g t)).trans ((cross _ e.property).2 (r g) (r t))

end MRScout.Residual
#print axioms MRScout.Residual.dual_step
#print axioms MRScout.Residual.dual_step_prod
#print axioms MRScout.Residual.dual_step_fixed
#print axioms MRScout.Residual.readers
