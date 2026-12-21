import Bridge.PowerReplacementTameRead
import Bridge.PowerReplacementTameLabels
import Bridge.HaarFiniteExcludeTransfer

/-!
# Actual wild and tame conductor coordinates

An assembled character has the assigned rank when the selected
generator values, the remaining visible inertia and the indicated
Frobenius labels match. At every tame place the comparison uses
the value in the conductor sample. No equality of entire characters
or unselected width-zero marks is required.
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

namespace ArrayData.MarkLift
variable {G : Type} [CommGroup G] {A : ArrayData E p d m} {ℓ : G →* Sampling.Cyclic p (d+1)}
  (R : A.MarkLift ℓ) (I : Finset Nat.Primes)
variable [Fintype G] {a : ℕ} {X : ℝ}
  (x : R.Full I) (y : Tame.Coordinates p a G X)

abbrev view (ℓ : G →* Sampling.Cyclic p (d+1)) (y : Tame.Coordinates p a G X) :=
  ℓ.comp (Tame.realize y).val

theorem read_view {v : Nat.Primes} (hv : v ≠ p) :
    Tame.read (view ℓ y) v = ℓ (PowerLocal.Split.value y.2 v) :=
  congrArg ℓ (Tame.read_value y hv)

theorem wild_view (g : GLoc p) (hg : g ∈ inertia p) :
    view ℓ y (North.loc p g) = ℓ (Tame.wild y.1 (North.loc p g)) :=
  congrArg ℓ (Tame.combine_wild y.1 y.2 g hg)

/-- These equalities concern the realized coordinate sample. In
particular the final Frobenius values need to be supplied separately. -/
structure Compatible : Prop where
  selected : ∀ i, PowerLocal.Split.value y.2 (R.place I x i) = (x.2 i).val
  elsewhere : ∀ v ∉ Set.range (R.place I x), v ≠ p → bad E p v ∨ 0 < width E p v →
    ℓ (PowerLocal.Split.value y.2 v) = Tame.read A.base.seed v
  wild : ∀ g ∈ inertia p, ℓ (Tame.wild y.1 (North.loc p g)) = A.base.seed (North.loc p g)
  values : ∀ v : ↥(A.domain I x.1.1), view ℓ y (Frob v.val) = x.1.2 v
  remaining : ∀ v (h : v ∈ active E p A.base.seed ∨ bad E p v), v ∉ I →
    view ℓ y (Frob v) = A.base.label ⟨v,A.base.covers v h⟩

namespace Compatible
variable {R I x y} (h : R.Compatible I x y)
include h

theorem match_read : R.ReadMatch I x (view ℓ y) where
  lc := (Tame.realize y).property.1.comp ℓ
  selected i := (read_view y (R.away_p I x i)).trans (congrArg ℓ (h.selected i))
  elsewhere v hv ne test := (read_view y ne).trans (h.elsewhere v hv ne test)
  wild g hg := (wild_view y g hg).trans (h.wild g hg)
  values := h.values
  remaining := h.remaining

theorem site_match :
    A.SiteMatch Orientation.conductor I (R.down I x).1 (R.down I x).2 (view ℓ y) :=
  (R.iff_match I x _).mp h.match_read

theorem rank_eq (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) :
    R.rank Orientation.conductor I x =
      finrank (ZMod p) (Higher.tupleSel E p d (decoded p d (ℓ.comp (Tame.realize y).val))) :=
  h.match_read.rank_eq odd hi

theorem full_subgroup (i : Fin m) :
    Subgroup.zpowers (Tame.read (Tame.realize y).val (R.place I x i)) = R.sub i := by
  rw [Tame.read_value y (R.away_p I x i),h.selected i]
  exact (x.2 i).property

theorem projected_order (i : Fin m) :
    orderOf (Tame.read (view ℓ y) (R.place I x i)) = p.val^((A.panel i).n+1) := by
  rw [h.match_read.selected i]
  exact (R.info i).projected_order (x.2 i)

end Compatible
end ArrayData.MarkLift
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.Compatible.site_match
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.Compatible.rank_eq
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.Compatible.full_subgroup
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.Compatible.projected_order
