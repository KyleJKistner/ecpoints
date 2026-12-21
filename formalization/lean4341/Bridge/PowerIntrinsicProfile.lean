import Bridge.PowerInactive

/-!
# The intrinsic residual Selmer group is a function of the signed profile

Record the full signed local characters at the active places, at p
and at every place of bad reduction. Elsewhere use the unramified
condition. This works equally for imprimitive characters.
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

abbrev localDecoded (γ : GLoc q →* (C)) : Additive (GLoc q) →+ Fin (p.val^(d+1)) :=
  MonoidHom.toAdditiveLeft ((cyclic p d).symm.toMonoidHom.comp γ)

def profileSpaces : Package E p (C) (∀ v, Submodule (k) (Curve.classesAt E p v)) :=
  fun a β v => if h : v ∈ a ∨ bad E p v then
    Higher.space E p d v (localDecoded p v d (β v h))
  else Curve.unramifiedAt E p v

def profileSelmer : Package E p (C) (Submodule (k) (Curve.residualH1 E p)) :=
  fun a β => withConditions E p (profileSpaces E p d a β)

include lcα odd in
theorem profile_local_eq :
    profile E p (profileSpaces E p d) α q = (W) := by
  unfold profile profileSpaces
  split
  · rfl
  · next hn => exact (intrinsic_inactive E p q d α lcα odd
      (fun h => hn (.inr h)) (fun h => hn (.inl h))).symm

include lcα odd in
theorem profile_selmer :
    profile E p (profileSelmer E p d) α = (A) :=
  congrArg (withConditions E p) (funext fun q => profile_local_eq E p q d α lcα odd)

variable (β : GQ →* Multiplicative (ZMod (p.val^(d+1)))) (lcβ : IsLocallyConstant β)
local notation "B" => Higher.tupleSel E p d (decoded p d β)


include lcα odd lcβ in
theorem same_intrinsic
    (ha : active E p α = active E p β)
    (he : ∀ v, v ∈ active E p α ∨ bad E p v → α.comp (North.loc v) = β.comp (North.loc v)) :
    (A) = (B) := by
  rw [← profile_selmer E p d α lcα odd,← profile_selmer E p d β lcβ odd]
  exact same_profile E p _ ha he

include lcα odd lcβ in
theorem same_localSpace
    (ha : q ∈ active E p α ↔ q ∈ active E p β)
    (he : q ∈ active E p α ∨ bad E p q → α.comp (North.loc q) = β.comp (North.loc q)) :
    (W) = localSpace E p q d β := by
  by_cases h : q ∈ active E p α ∨ bad E p q
  · change Higher.space E p d q (localDecoded p q d (α.comp (North.loc q))) = _
    rw [he h]
    rfl
  have hb := fun hb : bad E p q => h (.inr hb)
  have hn := fun hn : q ∈ active E p α => h (.inl hn)
  rw [intrinsic_inactive E p q d α lcα odd hb hn,
    intrinsic_inactive E p q d β lcβ odd hb (mt ha.mpr hn)]

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.profile_selmer
#print axioms ECPoints.PowerLocal.same_intrinsic
#print axioms ECPoints.PowerLocal.same_localSpace
