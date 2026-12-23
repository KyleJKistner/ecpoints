import MRField.Release.ScoutOneSided
import MRField.Arch
import MRField.Cohomology
import Mathlib.Algebra.Module.ZMod

/-!
# A finite stable subgroup as a continuous residual representation

The original module can have infinite exponent. Only the chosen
subgroup is required to be an elementary abelian p-group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
namespace MRScout.Residual.Transport
open OAI.NumberTheory.Transcendence Arith Arith.Local
open MRField Function Filter Topology Module
open scoped Classical

variable {F : Type} [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    {M : Type} [AddCommGroup M] (H : AddSubgroup M) [Module (ZMod p) H]
local notation "k" => ZMod p
local notation "B" => Arch.number F
local notation "back" => MulEquiv.symm (Arch.group F)
local notation "id₀" => MonoidHom.id (GK B)

variable (ρ : DiscreteAction (SAV.GK F) M)
    (stable : ∀ g : SAV.GK F, ∀ x ∈ H, ρ.act g x ∈ H)

def operate (g : GK B) : H →ₗ[k] H :=
  (((ρ.act (back g)).comp H.subtype).codRestrict H
    (fun x => stable _ _ x.property)).toZModLinearMap p

theorem compose (g t : GK B) (x : H) :
    operate p H ρ stable g (operate p H ρ stable t x) = operate p H ρ stable (g*t) x := by
  apply Subtype.ext
  change ρ.act (back g) (ρ.act (back t) x.val) = ρ.act (back (g*t)) x.val
  rw [map_mul,map_mul]
  rfl

theorem unit_action (x : H) : operate p H ρ stable (1 : GK B) x = x := by
  apply Subtype.ext
  change ρ.act (back 1) x.val = x.val
  rw [map_one,map_one]
  rfl

def action : GK B →* H ≃ₗ[k] H where
  toFun g := {
    operate p H ρ stable g with
    invFun := operate p H ρ stable g⁻¹
    left_inv := fun x => by
      change operate p H ρ stable g⁻¹ (operate p H ρ stable g x) = x
      rw [compose,inv_mul_cancel,unit_action]
    right_inv := fun x => by
      change operate p H ρ stable g (operate p H ρ stable g⁻¹ x) = x
      rw [compose,mul_inv_cancel,unit_action] }
  map_one' := LinearEquiv.ext (unit_action p H ρ stable)
  map_mul' g t := LinearEquiv.ext (fun x => (compose p H ρ stable g t x).symm)

theorem continuous_action [Finite H] : IsLocallyConstant (action p H ρ stable) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have one (x : H) : ∀ᶠ t in 𝓝 g, ρ.act (back t) x.val = ρ.act (back g) x.val :=
    (IsLocallyConstant.iff_eventually_eq _).mp
      ((ρ.lc x.val).comp_continuous (Arch.continuous_back F)) g
  filter_upwards [eventually_all.mpr one] with t ht
  exact LinearEquiv.ext (fun x => Subtype.ext (ht x))

end MRScout.Residual.Transport
#print axioms MRScout.Residual.Transport.operate
#print axioms MRScout.Residual.Transport.compose
#print axioms MRScout.Residual.Transport.unit_action
#print axioms MRScout.Residual.Transport.action
#print axioms MRScout.Residual.Transport.continuous_action
