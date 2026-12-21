import Bridge.PowerIntrinsicProfile
import Bridge.PowerIntrinsicDiagram

/-!
# One active change for actual characters

The two characters may differ on any number of quiet primes.
Only the active set and the signed local characters at the other
retained primes are required to match. The old group is the actual
residual Selmer group of the old character.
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
variable (β : GQ →* Multiplicative (ZMod (p.val^(d+1)))) (lcβ : IsLocallyConstant β)
local notation "B" => Higher.tupleSel E p d (decoded p d β)
local notation "r" => Curve.restrictAt E p q

/-- The character α adds one active prime q to the signed profile of β. -/
structure OneChange : Prop where
  active : q ∈ MarkedData.active E p α
  inactive : q ∉ MarkedData.active E p β
  rest : ∀ v, v ≠ q → (v ∈ MarkedData.active E p α ↔ v ∈ MarkedData.active E p β)
  same : ∀ v, v ≠ q → v ∈ MarkedData.active E p α ∨ bad E p v →
    α.comp (North.loc v) = β.comp (North.loc v)

namespace OneChange
variable {E p q d α β} (c : OneChange E p q d α β)

include c lcα lcβ odd in
theorem previous_eq (D : Presentation E p d α) (quiet : Set D.s)
    (hquiet : ∀ v ∈ quiet, Quiet E p v.val) :
    D.previous K quiet q = (B) := by
  unfold Presentation.previous Presentation.atPrime Higher.tupleSel
  apply congrArg (withConditions E p)
  funext v
  by_cases e : v = q
  · subst v
    rw [Function.update_self]
    exact (intrinsic_inactive E p q d β lcβ odd c.active.1 c.inactive).symm
  · rw [Function.update_of_ne e,D.conditions_intrinsic v K quiet hquiet odd]
    exact same_localSpace E p v d α lcα odd β lcβ (c.rest v e) (c.same v e)

include c lcα lcβ odd in
theorem balance :
    finrank (k) (B) + finrank (k) ((A).map (r)) =
      finrank (k) (A) + finrank (k) ((B).map (r)) := by
  obtain ⟨D⟩ := exists_presentation E p d α odd lcα
  let K₀ := Coef.standard p.val d
  have h := D.change_formula K₀ ∅ q
  rw [c.previous_eq K₀ lcα odd lcβ D ∅ (by simp),
    D.current_intrinsic K₀ ∅ (by simp) odd,D.intrinsic_rank K₀ ∅ (by simp) odd] at h
  exact h


include c lcα lcβ odd in
theorem width_bound :
    finrank (k) (A) ≤ finrank (k) (B) + width E p q ∧
    finrank (k) (B) ≤ finrank (k) (A) + width E p q := by
  obtain ⟨D⟩ := exists_presentation E p d α odd lcα
  let K₀ := Coef.standard p.val d
  have h := D.change_bound K₀ ∅ (by simp) q c.active
  rw [c.previous_eq K₀ lcα odd lcβ D ∅ (by simp),
    D.intrinsic_rank K₀ ∅ (by simp) odd] at h
  exact h

variable {j : ℕ} (card : Nat.card (inertiaImage p d α q) = p.val^j)
  (f : GLoc q) (hf : Froben q f)

include c lcα lcβ odd card hf in
theorem ineffective (h : ¬ effective p q d K α j f) : (B) = (A) := by
  obtain ⟨D⟩ := exists_presentation E p d α odd lcα
  have e := D.ineffective_unchanged K ∅ (by simp) q c.active odd card f hf h
  rw [c.previous_eq K lcα odd lcβ D ∅ (by simp),
    D.current_intrinsic K ∅ (by simp) odd] at e
  exact e

include c lcα lcβ odd in
theorem strict :
    (B) ⊓ LinearMap.ker (r) = (A) ⊓ LinearMap.ker (r) := by
  obtain ⟨D⟩ := exists_presentation E p d α odd lcα
  let K₀ := Coef.standard p.val d
  have h := D.common_kernel K₀ ∅ q
  rw [c.previous_eq K₀ lcα odd lcβ D ∅ (by simp),
    D.current_intrinsic K₀ ∅ (by simp) odd] at h
  exact h

end OneChange
end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.OneChange.previous_eq
#print axioms ECPoints.PowerLocal.OneChange.balance
#print axioms ECPoints.PowerLocal.OneChange.width_bound
#print axioms ECPoints.PowerLocal.OneChange.ineffective
#print axioms ECPoints.PowerLocal.OneChange.strict
