import Bridge.PowerLocalAll
import Bridge.NorthConditions
import Bridge.PrimeBasis

/-!
# The higher residual diagram as conditions on ordinary cohomology

At every retained place transport the positive image through the actual
residual-action equality. At an omitted place use the unramified condition.
This gives a linear equivalence on Selmer spaces, with no comparison of
distinct choices of support required. At an active place the image has
dimension exactly the width and the effective alternative gives a complement.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 8500
set_option synthInstance.maxHeartbeats 200000
namespace ECPoints.PowerLocal
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open ECPoints.Global.NorthBridge
open ECPoints.Local.Points
open ECPoints.Local.Unramified (archive_positive archiveEquiv_mk)
open Selmer Primitive ContinuousFibre ResidualRows ArithDual.Audit
open Module ECPoints.PrimePowerSwitch
open scoped Matrix Topology ECPoints.Tate Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)

theorem move_test {L R : GLoc q →* Module.End (ZMod p) (Leaf p)}
    (e : L = R) (Y : Positive R (𝓝)) (z : placeCycles R (𝓝)) :
    z.val ∈ ResidualRows.localImage Y ↔ z.val ∈ precycles (Pos (movePositive p e Y)) := by
  subst R
  change z.val ∈ ResidualRows.localImage Y ↔ z.val ∈ precycles (Pos Y)
  rw [mem_precycles]
  have h := archive_positive Y ((placeBoundaries L (𝓝)).mkQ z)
  rw [archiveEquiv_mk] at h
  exact (ResidualSelmerEquiv.localImage_iff Y z).trans h.symm

theorem fixed_unramified :
    finrank (ZMod p) (LinearMap.ker (FibreSubgroup.principal (Curve.localRep E p q))) =
      finrank (ZMod p) (Curve.unramifiedAt E p q) := by
  rw [Curve.unramified_fixed]
  have h : LinearMap.ker (FibreSubgroup.principal (Curve.localRep E p q)) =
      Representation.invariants (Curve.localRep E p q) := by
    ext x
    rw [LinearMap.mem_ker,Representation.mem_invariants]
    exact ⟨fun e g => sub_eq_zero.mp (congrFun e g),
      fun e => funext fun g => sub_eq_zero.mpr (e g)⟩
  rw [h]

namespace Presentation
variable {E p} {d : ℕ} {α : North.GQ →* Multiplicative (ZMod (p.val^(d+1)))}
  (D : Presentation E p d α) (K : Coef.Model p.val (p.val^(d+1)))
  (quiet : Set D.s) (hquiet : ∀ v ∈ quiet, Quiet E p v.val)

local notation "G" => Higher.diagram E p d D.hp D.good K D.χ D.lc D.M quiet
local notation "A" => Higher.matrix E p d D.hp D.good K D.χ
local notation "R" => Higher.local_rep E p d D.hp D.good K D.χ
local notation "k" => ZMod p

def conditions (q : Nat.Primes) : Submodule (ZMod p) (Curve.classesAt E p q) :=
  if h : q ∈ D.s then Pos (movePositive p ((R) q).symm ((G).pos ⟨q,h⟩))
  else Curve.unramifiedAt E p q

theorem inside (v : D.s) :
    D.conditions K quiet v.val = Pos (movePositive p ((R) v.val).symm ((G).pos v)) :=
  dite_eq_left v.property

theorem outside (h : q ∉ D.s) : D.conditions K quiet q = Curve.unramifiedAt E p q :=
  dite_eq_right h

theorem realizes (v : D.s) : realizesAt E p D.M (D.conditions K quiet) (G) v := by
  intro z
  rw [inside]
  exact move_test p v.val ((R) v.val).symm _ z

/-- The conditions on the absolute group describe this precise diagram. -/
def residualEquiv :
    GlobalSelmer (G) ≃ₗ[ZMod p] withConditions E p (D.conditions K quiet) :=
  conditionsEquiv E p (allowed_good E p D.hp D.good) D.M (D.conditions K quiet)
    (G) (Higher.residual E p d D.hp D.good K D.χ) (D.realizes K quiet)
    (fun q h => D.outside q K quiet h)

theorem residual_finite (odd : 3 ≤ p.val) :
    Finite (withConditions E p (D.conditions K quiet)) := by
  let := Global.Prime.selmer_finite point D.hp D.M (G) odd D.finite
  exact Finite.of_injective _ (D.residualEquiv K quiet).symm.injective

theorem residual_rank :
    finrank (ZMod p) (GlobalSelmer (G)) =
      finrank (ZMod p) (withConditions E p (D.conditions K quiet)) :=
  (D.residualEquiv K quiet).finrank_eq

variable (hq : q ∈ MarkedData.active E p α)

include hquiet in
theorem conditions_active : D.conditions K quiet q = D.localImage q K hq :=
  (D.inside K quiet (D.site q hq)).trans (D.diagram_image q K hq quiet hquiet)

theorem retained_rank (v : D.s) (hv : v ∉ quiet) :
    finrank (ZMod p) (D.conditions K quiet v.val) =
      finrank (ZMod p) (Curve.unramifiedAt E p v.val) +
        if v.val.val = p.val then 1 else 0 := by
  let := tupleOrder K.C (tateData E p D.hp D.good)
    (rfl : p.val^(d+1) = p.val^(d+1)) K.primitive (unramifiedPoints E D.s)
  have h := Global.PowerLocal.chartPositiveRank K.C (A) (G)
    (Higher.data E p d D.hp D.good K D.χ D.lc) (Higher.frame E p d D.hp D.good K D.χ D.lc)
    (Higher.act E p d D.hp D.good K D.χ D.lc) v (Higher.chart E p d D.hp D.good K D.χ D.lc v.val)
    (Higher.active_residual E p d D.hp D.good K D.χ D.lc D.M quiet v hv)
  rw [inside]
  refine (movePositive_rank p ((R) v.val).symm ((G).pos v)).trans (h.trans ?_)
  change finrank (ZMod p) (LinearMap.ker (FibreSubgroup.principal
    ((SwitchRing.Frame.action (A) K.C.ρ).comp (Global.Prime.loc point D.s v.val)))) + _ = _
  rw [Higher.local_rep]
  exact congrArg (fun n : ℕ => n + if v.val.val = p.val then 1 else 0) (fixed_unramified E p v.val)

theorem image_width :
    finrank (ZMod p) (D.localImage q K hq) = MarkedData.width E p q := by
  have hn : q ≠ p := fun h => hq.1 (.inl h)
  have hg : Ramification.Good E q := by_contra fun h => hq.1 (.inr h)
  have h := D.retained_rank K ∅ (D.site q hq) (by simp)
  change finrank (ZMod p) (D.conditions K ∅ q) =
    finrank (ZMod p) (Curve.unramifiedAt E p q) + (if q.val = p.val then 1 else 0) at h
  rw [D.conditions_active q K ∅ (by simp) hq,ite_eq_right
    (show q.val ≠ p.val from fun e => hn (Subtype.ext e)),add_zero,
    Curve.unramified_good_frob E p q hn hg] at h
  exact h

include hquiet hq in
theorem active_rank :
    finrank (ZMod p) (D.conditions K quiet q) = MarkedData.width E p q := by
  rw [D.conditions_active q K quiet hquiet hq,D.image_width q K hq]

variable (odd : 3 ≤ p.val) {j : ℕ} (card : Nat.card (inertiaImage p d α q) = p.val^j)
  (f : GLoc q) (hf : Froben q f)

include hquiet hq odd card hf in
theorem active_split :
    (IsCompl (D.conditions K quiet q) (Curve.unramifiedAt E p q) ↔ effective p q d K α j f) ∧
    (D.conditions K quiet q = Curve.unramifiedAt E p q ↔ ¬ effective p q d K α j f) := by
  rw [D.conditions_active q K quiet hquiet hq]
  obtain ⟨ht,he⟩ := D.classify q K hq odd card f hf
  refine ⟨⟨fun h => ht.mp h.inf_eq_bot,fun a => ?_⟩,he⟩
  let := Curve.finite_at E p q
  have hn : q ≠ p := fun h => hq.1 (.inl h)
  have hg : Ramification.Good E q := by_contra fun h => hq.1 (.inr h)
  refine IsCompl.of_eq (ht.mpr a) (Submodule.eq_top_of_finrank_eq ?_)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (D.localImage q K hq) (Curve.unramifiedAt E p q)
  rw [ht.mpr a,finrank_bot,add_zero,D.image_width q K hq] at h
  rw [h,Curve.unramified_all E p q odd,ite_eq_right hn,add_zero,two_mul,
    Curve.unramified_good_frob E p q hn hg]
  rfl

end Presentation
end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.Presentation.residualEquiv
#print axioms ECPoints.PowerLocal.Presentation.active_rank
#print axioms ECPoints.PowerLocal.Presentation.active_split
