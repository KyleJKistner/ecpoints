import Bridge.CommonHistoryFreedom
import Bridge.ProcyclicNorth

/-!
# Absolute and finite silent elements of the exposed recording
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Reef North
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Curve
open Selmer Selmer.Primitive Selmer.SwitchRing ReadRing DualNumber TrivSqZeroExt ResidualRows Matrix
open scoped Classical Fin.CommRing ECPoints.Tate


open ECPoints.Global.Prime.Excision
open Selmer.SwitchRing.Frame (Two)
open ECPoints.Global.RelativeVariety Residues ECPoints.PrimePowerSwitch
open Selmer.SwitchRing.Frame.Arithmetic
open CommonHistory
open scoped Topology

namespace PairSchedule

attribute [local instance] arrayStar ReadRing.finite ReadRing.module_finite

variable {p : Nat.Primes} {k j l d : ℕ} {I : Type}
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : ProfileChar p k)
    (place : Fin j × Fin l ↪ I) (q : Fin j × Fin l) (r : Fin j × Fin l → ℕ)
    (U : Finset Nat.Primes) (η : ↥(earlier r q) → ProfileChar p k)
    (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
    (odd : 2 < p.val)


namespace Packet

variable {E χ place q r U η b odd} (a : Packet E χ place q r U η b odd)


local notation "R" => OldRing p r q
local notation "T" => Subtype (· ∈ earlier r q)
local notation "ζ" => priorSigns q r η
local notation "J" => jointSubgroup E q r η
local notation "σ₀" => priorResidue q r p
open Selmer.Frobenius Selmer.Coprime
open Selmer.SwitchRing.Frame (form)

theorem weight_residue (g : North.GQ) :
    σ₀ (priorWeight q r p k η g) = 1 := by
  simp [priorWeight, priorResidue, prefix_apply, map_prod, augmentation_variable]

theorem absolute_symmetric : a.absolute.Symmetric :=
  fun g i j => a.symm (π a.s g) i j

theorem cyclotomic (g : North.GQ) :
    a.absolute.χ g = algebraMap (ZMod p) R (North.cycl₁ p g).val := by
  change algebraMap (ZMod p) R (Prime.character a.W.hp (π a.s g)) = _
  exact congrArg (algebraMap (ZMod p) R) (π_tate p (Detection.away a.W.hp) g)

theorem reduction (g : North.GQ) (x : Two → R) :
    Prefix.reduce σ₀ (a.absolute.L g x) =
      Curve.residual E p g (Prefix.reduce σ₀ x) := by
  change Prefix.reduce σ₀ (a.W.β (π a.s g) x) = _
  rw [a.W.old]
  exact Prefix.reduction _ _ _ (weight_residue (η := η)) g x

theorem silent {g : North.GQ} (split : North.cycl₁ p g = 1)
    (fixed : ∀ x, Curve.residual E p g x = x → x = 0) :
    a.absolute.Silent g :=
  a.absolute.silent_of_residue (by rw [a.cyclotomic, split, Units.val_one, map_one])
    ((old_nilpotent (p := p) (q := q) (r := r)).trans Ideal.zero_eq_bot.symm)
    (Prefix.reduce σ₀) (fun y => ⟨_,Prefix.back _ y⟩)
    (Prefix.kernel σ₀) (Curve.residual E p g).toAddMonoidHom (a.reduction g) fixed

theorem quiet {v : Nat.Primes} (hv : Quiet E p v) (split : p.val ∣ v.val-1) :
    a.absolute.Silent (Frob v) :=
  a.silent ((split_iff p hv.away).mpr split) hv.fixed

theorem recording_value (g : North.GQ) :
    a.record.descend.value (a.record.π (π a.s g)) = a.absolute.value g :=
  a.record.value (π a.s g)

theorem frobenius_value (v : Nat.Primes) :
    (a.W.table odd a.sites a.x.x).value (History.frobenius a.s v) = a.absolute.value (Frob v) := by
  change (a.W.table odd a.sites a.x.x).value (Prime.loc point a.s v (North.frob v)) = _
  rw [← loc_square]
  rfl

#print axioms silent
#print axioms frobenius_value

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
