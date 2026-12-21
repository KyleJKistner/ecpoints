import Bridge.PowerStageDrop
import Bridge.CompactRank
import Bridge.OneClass

/-!
# A local rank inequality at every effective width

The localized images before and after the change lie in complementary
subspaces. Scalar reciprocity makes them mutually orthogonal. Restrict
the pairing to obtain independent equations on the unramified plane.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 205000
namespace ECPoints.PowerLocal
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open ECPoints.Global.NorthBridge
open ECPoints.Local.Points
open Selmer Primitive ContinuousFibre ArithDual.Audit ResidualRows
open scoped Matrix Topology ECPoints.Tate Fin.CommRing

open Module

theorem paired_dimension {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (P : V →ₗ[k] V →ₗ[k] k)
    (U W J : Submodule k V) (orth : ∀ x, (∀ y ∈ U, P x y = 0) → x ∈ U)
    (dis : IsCompl W U) (iso : ∀ x ∈ J, ∀ y ∈ J, P x y = 0) :
    finrank k (J ⊓ W : Submodule k V) + finrank k (J ⊓ U : Submodule k V) ≤ finrank k U := by
  let A := J ⊓ W
  let B := J ⊓ U
  let L := Submodule.inclusion (show B ≤ U from inf_le_right)
  let F : A →ₗ[k] U →ₗ[k] k := (P.comp A.subtype).compl₂ U.subtype
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hu : x.val ∈ U := orth _ (fun y hy => LinearMap.congr_fun hx ⟨y,hy⟩)
    exact Subtype.ext ((Submodule.disjoint_def.mp dis.disjoint) x.val x.property.2 hu)
  have h := (Global.CompactRank.annihilator L F inj
    (fun x y => iso x.val x.property.1 y.val y.property.1)).1
  have e : finrank k (LinearMap.range L) = finrank k B :=
    (LinearEquiv.ofInjective L (Submodule.inclusion_injective _)).finrank_eq.symm
  rw [e] at h
  exact h

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
open Module ECPoints.PrimePowerSwitch
open scoped Classical
variable (d : ℕ) (K : Coef.Model p.val (p.val^(d+1)))
  (α : North.GQ →* Multiplicative (ZMod (p.val^(d+1))))

local notation "W" => localSpace E p q d α
local notation "U" => Curve.unramifiedAt E p q
local notation "k" => ZMod p
local notation "A" => Higher.tupleSel E p d (decoded p d α)

open MarkedData
local notation "C" => Multiplicative (ZMod (p.val^(d+1)))
variable (lcα : IsLocallyConstant α) (odd : 3 ≤ p.val)
open Filter
variable (T : Set Nat.Primes)
local notation "r" => Curve.restrictAt E p q
local notation "X" => stage E p d α T
local notation "Y" => stage E p d α (insert q T)
local notation "F" => retainedEffective E p d α
local notation "H" => Curve.classesAt E p q
local notation "V" => Curve.residualH1 E p
local notation "D" => omitAt E p q d α T
local notation "I" => openImage E p q d α T
local notation "P" => Curve.localPairing E p q (coordinates p)


include odd lcα in
theorem width_balance (hp : p ∉ T) (ht : q ∉ T) (hq : q ∈ (F)) :
    finrank (k) (X) + 2 * finrank (k) ((Y).map (r)) ≤
      finrank (k) (Y) + width E p q := by
  let := Curve.finite_at E p q
  have he : q ≠ p := fun e => hq.1.1 (.inl e)
  have hg : Ramification.Good E q := by_contra fun h => hq.1.1 (.inr h)
  have hu := Curve.unramified_good_frob E p q he hg
  let line := Curve.localLine p q
  let J := ArithDual.post line.toLinearMap (P)
  have h := paired_dimension J (U) (W) (I)
    (fun x hx => (Curve.unramified_perp E p q (coordinates p) odd he.symm x).mpr
      (fun y hy => (map_eq_zero_iff line line.injective).mp (hx y hy)))
    (effective_complement E p q d α lcα odd hq)
    (fun x hx y hy => (map_eq_zero_iff line line.injective).mpr
      (open_iso E p q d α lcα odd T hp hq.1 x hx y hy))
  rw [← new_image E p q d α T ht,← old_image E p q d α T,hu] at h
  have eq := stage_balance E p q d α lcα odd T
  change _ ≤ width E p q at h
  rw [two_mul,← Nat.add_assoc,← eq,Nat.add_assoc]
  exact Nat.add_le_add_left h _

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.width_balance
