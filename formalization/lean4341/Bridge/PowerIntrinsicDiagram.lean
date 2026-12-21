import Bridge.PowerIntrinsic
import Bridge.PowerLocalStep
import Bridge.PowerConstant

/-!
# Absolute Selmer groups and intrinsic spaces at every place

The marked presentation, its auxiliary support and its choice of
quiet places all yield the intrinsic residual subspace of H¹.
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


namespace Presentation
variable {E p d α} (D : Presentation E p d α)
  (quiet : Set D.s) (hquiet : ∀ v ∈ quiet, Quiet E p v.val) (odd : 3 ≤ p.val)

include hquiet odd in
theorem conditions_intrinsic : D.conditions K quiet q = (W) := by
  rw [← D.test_eq]
  by_cases hq : q ∈ D.s
  · refine (D.inside K quiet ⟨q,hq⟩).trans ?_
    exact move_intrinsic p q (Higher.local_rep E p d D.hp D.good K D.χ q)
      _ _ (Higher.realizes E p d D.hp D.good K D.χ D.lc D.M quiet odd hquiet ⟨q,hq⟩)
  · exact (D.outside q K quiet hq).trans
      (Higher.outside_test E p d D.hp D.good K D.χ D.lc q hq).symm

include hquiet odd in
theorem current_intrinsic : D.current K quiet = (A) := by
  unfold current Higher.tupleSel
  exact congrArg (withConditions E p) (funext fun v => D.conditions_intrinsic v K quiet hquiet odd)

include hquiet odd in
theorem intrinsic_rank :
    finrank (k) (GlobalSelmer (Higher.diagram E p d D.hp D.good K D.χ D.lc D.M quiet)) =
      finrank (k) (A) :=
  (D.residual_rank K quiet).trans
    (congrArg (fun S : Submodule (k) (Curve.residualH1 E p) => finrank (k) S)
      (D.current_intrinsic K quiet hquiet odd))

end Presentation

variable (odd : 3 ≤ p.val) (lcα : IsLocallyConstant α)

include odd lcα in
theorem intrinsic_finite : Finite (A) := by
  obtain ⟨D⟩ := exists_presentation E p d α odd lcα
  rw [← D.absolute_eq]
  exact Higher.finite_residual E p d D.hp D.good (Coef.standard p.val d)
    D.χ D.lc D.M ∅ odd (by simp) D.finite

include odd lcα in
theorem intrinsic_width (hq : q ∈ MarkedData.active E p α) :
    finrank (k) (W) = MarkedData.width E p q := by
  obtain ⟨D⟩ := exists_presentation E p d α odd lcα
  let K₀ := Coef.standard p.val d
  rw [← D.intrinsic q K₀ hq,D.image_width]

include odd lcα in
theorem intrinsic_split (hq : q ∈ MarkedData.active E p α)
    {j : ℕ} (card : Nat.card (inertiaImage p d α q) = p.val^j)
    (f : GLoc q) (hf : Froben q f) :
    (IsCompl (W) (U) ↔ effective p q d K α j f) ∧
    ((W) = (U) ↔ ¬ effective p q d K α j f) := by
  obtain ⟨D⟩ := exists_presentation E p d α odd lcα
  rw [← D.conditions_intrinsic q K ∅ (by simp) odd]
  exact D.active_split q K ∅ (by simp) hq odd card f hf

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.Presentation.current_intrinsic
#print axioms ECPoints.PowerLocal.Presentation.intrinsic_rank
#print axioms ECPoints.PowerLocal.intrinsic_width
#print axioms ECPoints.PowerLocal.intrinsic_split
