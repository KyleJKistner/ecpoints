import Bridge.PowerReplacementConductorBands

/-!
# Rows for the true marked extension

A record gives all the arithmetic conclusions for a resampling table
row. Its two constant-data conditions concern the removed baseline and
the support divisor. No hypothesis on the relative sizes of the rows,
the screen failure probability or replacement error enters here.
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
variable (J : ConductorBands E m ℓ) [Fintype G] {a : ℕ} {Y : ℝ}
  (y : Tame.Coordinates p a G Y) (odd : 3 ≤ p.val)
  (hG : IsPGroup p.val G) {X : ℝ} (c : (J.model y odd).A.Core)
  (z : (J.model y odd).A.Values (J.model y odd).I c) (φ : ↥(MarkedSpace G X))

structure Observed : Prop where
  kind : J.Kind y odd c φ
  baseline : Removed.baseline ℓ J.T y =
    Removed.baseline ℓ J.T (Tame.markedCoordinates p odd hG φ)
  divisor : Removed.divisor J.T y =
    Removed.divisor J.T (Tame.markedCoordinates p odd hG φ)
  rest : Removed.InvisibleOff ℓ J.T (Tame.markedCoordinates p odd hG φ)
    E ((J.model y odd).A.place c)
  directions : ∀ i, ℓ (Tame.read φ.val.val ((J.model y odd).A.place c i)) = (c.2 i).val
  values : ∀ q : ↥((J.model y odd).A.sites (J.model y odd).I c),
    ℓ (φ.val.val (Frob q.val)) = z q

namespace Observed
variable {J y odd hG c z φ} (h : J.Observed y odd hG c z φ)
include h

theorem site_match :
    (J.model y odd).A.SiteMatch (J.model y odd).D (J.model y odd).I c z (ℓ.comp φ.val.val) :=
  (J.lift y odd).match_record φ J.T c z (J.found y odd c φ h.kind) odd hG
    h.baseline h.rest h.directions h.values

theorem completed :
    (J.model y odd).A.completed (J.model y odd).B c.1 ∣ kwConductor (fixedField φ.val) := by
  change (J.model y odd).A.completed (Removed.divisor J.T y) c.1 ∣ _
  rw [h.divisor]
  exact (J.found y odd c φ h.kind).completed_row J.T (J.place_deleted y odd c)
    odd hG c.1 (fun _ => rfl)

theorem rank (hi : (residual E p).IsIrreducible) :
    (J.model y odd).A.markedRank (J.model y odd).D (J.model y odd).I ⟨c,z⟩ =
    finrank (ZMod p) (Higher.tupleSel E p d (decoded p d (ℓ.comp φ.val.val))) :=
  h.site_match.rank_eq odd hi

end Observed
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.Observed.site_match
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.Observed.completed
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.Observed.rank
