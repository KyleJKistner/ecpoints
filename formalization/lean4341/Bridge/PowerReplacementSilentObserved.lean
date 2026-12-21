import Bridge.PowerReplacementSilentInjective

/-!
# The observed row of an assembled marking

Any actual marked character equal to a replacement has the prescribed
record, with its original denominator, deleted support and all labels.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions Selmer.Support
open Assignment (Inputs)
open ECPoints.Conductor ECPoints.Conductor.HaarFinite
open ECPoints.Statement
attribute [local instance] isGalois_fixedField
variable {G : Type} [CommGroup G] {ℓ : G →* Sampling.Cyclic p (d+1)}

namespace ConductorBands
variable {J : ConductorBands E m ℓ}
namespace SilentBand
variable (P : J.SilentBand) [Fintype G] {a : ℕ} {Y : ℝ}
  (y : Tame.Coordinates p a G Y) (odd : 3 ≤ p.val)
variable (x : P.Draw y odd)
local notation "A₀" => RankStratum.A (J.model y odd)
local notation "R₀" => J.lift y odd
local notation "D₀" => Orientation.conductor
local notation "q₀" => Subtype.val (Prod.fst (Prod.snd x))
local notation "v₀" => ArrayData.place (A₀) (P.core y odd x)

variable (hG : IsPGroup p.val G) {X : ℝ} (φ : ↥(MarkedSpace G X))
  (e : φ.val.val = P.assembled y odd x)

include e hG in
theorem direct :
    J.Direct y odd (P.core y odd x) (P.result y odd (P.core y odd x) x.2) φ where
  kind i := by
    rw [marked_inertiaImage_eq,
      Tame.inertia_eq_zpowers_read p _ (P.place_ne y odd x i) hG _ (Tame.marked_lc _),
      e,P.slot_read y odd x i]
    exact (x.1.2 i).property
  wild g hg := by
    have miss : p ∉ Set.range v₀ := fun ⟨i,he⟩ => P.place_ne y odd x i he
    rw [e,P.off y odd x miss (P.pivot_ne y odd x).symm g hg,Removed.old_wild _ _ g hg]
  old q hq ne := by
    have miss : q ∉ Set.range v₀ := fun ⟨i,he⟩ => hq (he ▸ J.place_deleted y odd _ i)
    have hv : q ≠ x.2.1.val := fun e => hq (e.symm ▸ P.inside_at x.2)
    rw [e,← Removed.old_read J.T y ne hq]
    exact (P.off y odd x miss hv _ (Tame.lift_mem _)).symm
  deleted q hq miss ne test := by
    have hv : q ≠ x.2.1.val := by
      intro ha
      subst q
      exact test.elim (P.good_at _) (P.width_zero _).not_gt
    rw [e,Tame.read,P.off y odd x miss hv _ (Tame.lift_mem _),
      Removed.old_blank _ _ ne hq (Tame.lift_mem _),map_one]
  directions i := by
    rw [e,P.slot_read y odd x i]
    rfl
  values v := by
    rw [e]
    exact P.value y odd x v

include e in
theorem observed :
    J.Observed y odd hG (P.core y odd x) (P.result y odd (P.core y odd x) x.2) φ :=
  (P.direct y odd x hG φ e).observed hG

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.direct
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.observed
