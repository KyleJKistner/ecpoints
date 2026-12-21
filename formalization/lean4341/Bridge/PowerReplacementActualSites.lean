import Bridge.PowerReplacementBaseline

/-!
# Matching the true conductor sample with the marked table

Deleting the changing bands gives the baseline. The test on the
other deleted marks allows arbitrary quiet primes and also those
whose projection is trivial. All old active and bad Frobenius labels
are included in the observed table.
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
namespace ArrayData.MarkLift
variable {G : Type} [CommGroup G] {A : ArrayData E p d m} {ℓ : G →* Sampling.Cyclic p (d+1)}
  (R : A.MarkLift ℓ)
variable [Fintype G] {X : ℝ} (φ : ↥(MarkedSpace G X))

variable {a : ℕ} {y : Tame.Coordinates p a G X} {v : Fin m → Nat.Primes} (T : PrimeSet)

namespace Located
variable {R} (h : R.Located y v) (base : A.base.seed = Removed.baseline ℓ T y)
  (rest : Removed.InvisibleOff ℓ T y E v)

include base rest in
theorem from_removed : R.Compatible A.base.kept (h.observe A.base.kept) y := by
  apply h.all_old
  · rw [base]
    exact Removed.elsewhere ℓ T y E rest
  · rw [base]
    exact fun g hg => (Removed.wild ℓ T y g hg).symm

end Located

namespace Found
variable {R φ} (h : R.Found φ v) (odd : 3 ≤ p.val) (hG : IsPGroup p.val G)
  (base : A.base.seed = Removed.baseline ℓ T (Tame.markedCoordinates p odd hG φ))
  (rest : Removed.InvisibleOff ℓ T (Tame.markedCoordinates p odd hG φ) E v)

include base rest in
theorem match_old :
    A.SiteMatch Orientation.conductor A.base.kept
      (R.down A.base.kept (h.extract odd hG A.base.kept)).1
      (R.down A.base.kept (h.extract odd hG A.base.kept)).2 (ℓ.comp φ.val.val) := by
  have hm := ((h.located odd hG).from_removed T base rest).site_match
  rw [projected odd hG] at hm
  exact hm

include base rest in
theorem observed_rank (hi : (residual E p).IsIrreducible) :
    R.rank Orientation.conductor A.base.kept (h.extract odd hG A.base.kept) =
      finrank (ZMod p) (Higher.tupleSel E p d (decoded p d (ℓ.comp φ.val.val))) :=
  (h.match_old T odd hG base rest).rank_eq odd hi

end Found

theorem match_record (c : A.Core) (z : A.Values A.base.kept c)
    (h : R.Found φ (A.place c)) (odd : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (base : A.base.seed = Removed.baseline ℓ T (Tame.markedCoordinates p odd hG φ))
    (rest : Removed.InvisibleOff ℓ T (Tame.markedCoordinates p odd hG φ) E (A.place c))
    (directions : ∀ i, ℓ (Tame.read φ.val.val (A.place c i)) = (c.2 i).val)
    (values : ∀ q : ↥(A.sites A.base.kept c), ℓ (φ.val.val (Frob q.val)) = z q) :
    A.SiteMatch Orientation.conductor A.base.kept c z (ℓ.comp φ.val.val) := by
  have hh := h.match_old T odd hG base rest
  refine ⟨hh.lc,?_,hh.elsewhere,values,hh.remaining⟩
  intro i
  exact Orientation.inertia_of_read _ _ _ hh.lc (h.away i) InertiaType.cyclic_p (directions i)

end ArrayData.MarkLift
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.Located.from_removed
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.Found.match_old
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.Found.observed_rank
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.match_record
