import Bridge.PowerStage
import Bridge.PowerLocalPairing
import Bridge.PowerLocalPerp

/-!
# Self-dual intermediate conditions for arbitrary signed characters

This statement needs no global irreducibility. At p retain the full
Kummer condition. At every other prime an unramified condition can
replace the actual one independently.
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

local notation "P" => Curve.localPairing E p q (coordinates p)
local notation "H" => Curve.classesAt E p q

def SelfPerp (V : Submodule (k) (H)) : Prop :=
  ∀ x, x ∈ V ↔ ∀ y ∈ V, (P) x y = 0

include odd lcα in
theorem intrinsic_perp : SelfPerp E p q (W) := by
  obtain ⟨D⟩ := exists_presentation E p d α odd lcα
  let K₀ := Coef.standard p.val d
  rw [← D.conditions_intrinsic q K₀ ∅ (by simp) odd]
  by_cases hq : q ∈ D.s
  · exact D.condition_perp K₀ ∅ (by simp) odd ⟨q,hq⟩
  rw [D.outside q K₀ ∅ hq]
  exact Curve.unramified_perp E p q (coordinates p) odd (fun e => hq (e ▸ D.hp))

include odd lcα in
theorem stage_perp (hp : p ∉ T) : SelfPerp E p q (stageAt E p d α T q) := by
  unfold stageAt
  split
  · next h => exact Curve.unramified_perp E p q (coordinates p) odd (fun e => hp (e.symm ▸ h))
  · exact intrinsic_perp E p q d α lcα odd

include odd lcα in
theorem effective_complement (hq : q ∈ (F)) : IsCompl (W) (U) := by
  let K₀ := Coef.standard p.val d
  obtain ⟨D⟩ := exists_presentation E p d α odd lcα
  obtain ⟨j,_,_,hj⟩ := D.active_order q hq.1
  exact (intrinsic_split E p q d K₀ α odd lcα hq.1 hj _ (froben_frob q)).1.mpr
    ((effective_iff E p q d K₀ α lcα odd hq.1 hj _ (froben_frob q)).mp hq)


include odd lcα in
theorem effective_axis (hq : q ∈ (F)) (width₁ : width E p q = 1)
    (V : Submodule (k) (H)) (hV : SelfPerp E p q V) :
    V = (U) ∨ V = (W) := by
  let := Curve.finite_at E p q
  let I := Curve.localLine p q
  let J := ArithDual.post I.toLinearMap (P)
  have aux (L : Submodule (k) (H)) (hL : SelfPerp E p q L) (x : (H)) :
      x ∈ L ↔ ∀ y ∈ L, J x y = 0 := by
    rw [hL x]
    exact forall_congr' fun _ => forall_congr' fun _ =>
      (map_eq_zero_iff I I.injective).symm
  have sy (x y : (H)) : J x y = J y x :=
    congrArg I (symmetric_cup (Curve.local_lc E p q) (Curve.scalar_conditions p q)
      (Curve.volume_sim E p q (coordinates p)) x y)
  have hu : SelfPerp E p q (U) :=
    Curve.unramified_perp E p q (coordinates p) odd (fun e => hq.1.1 (.inl e.symm))
  exact split_axis J sy (Global.Arithmetic.two_ne_zero odd) _ _ _
    (effective_complement E p q d α lcα odd hq)
    ((intrinsic_width E p q d α odd lcα hq.1).trans width₁)
    (aux _ hu) (aux _ (intrinsic_perp E p q d α lcα odd)) (aux _ hV)

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.stage_perp
#print axioms ECPoints.PowerLocal.effective_complement
#print axioms ECPoints.PowerLocal.effective_axis
