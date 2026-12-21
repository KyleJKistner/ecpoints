import Bridge.PowerReplacementTame
import Bridge.PowerReplacementOrder

/-!
# Exactly the inertia data needed for a projected sample

At each tame place a single read suffices. At p we retain the inertial
restriction. Positive width and the designated bad primes are the
only places requiring comparison outside the varying bands.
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
variable (x : R.Full I) (α : GQ →* Sampling.Cyclic p (d+1))

theorem away_p (i : Fin m) : R.place I x i ≠ p :=
  fun e => R.levels.good i _ (R.inBand I x i).1 (.inl e)

theorem misses_p : p ∉ Set.range (R.place I x) :=
  fun ⟨i,h⟩ => R.away_p I x i h

structure ReadMatch : Prop where
  lc : IsLocallyConstant α
  selected : ∀ i, Tame.read α (R.place I x i) = ℓ (x.2 i).val
  elsewhere : ∀ v ∉ Set.range (R.place I x), v ≠ p → bad E p v ∨ 0 < width E p v →
    Tame.read α v = Tame.read A.base.seed v
  wild : ∀ g ∈ inertia p, α (North.loc p g) = A.base.seed (North.loc p g)
  values : ∀ v : ↥(A.domain I x.1.1), α (Frob v.val) = x.1.2 v
  remaining : ∀ v (h : v ∈ active E p A.base.seed ∨ bad E p v), v ∉ I →
    α (Frob v) = A.base.label ⟨v,A.base.covers v h⟩

theorem iff_match :
    R.ReadMatch I x α ↔ A.SiteMatch Orientation.conductor I (R.down I x).1 (R.down I x).2 α := by
  constructor
  · intro h
    refine ⟨h.lc,?_,?_,h.values,h.remaining⟩
    · intro i
      exact Orientation.inertia_of_read (R.place I x i) _ _ h.lc (R.away_p I x i)
        InertiaType.cyclic_p (h.selected i)
    · intro v hv test
      by_cases e : v = p
      · subst v
        exact h.wild
      exact Tame.same_on_inertia p v e InertiaType.cyclic_p h.lc A.base.lc (h.elsewhere v hv e test)
  · intro h
    refine ⟨h.lc,?_,?_,h.elsewhere p (R.misses_p I x) (.inl (.inl rfl)),h.values,h.remaining⟩
    · intro i
      exact (h.selected i _ (Tame.lift_mem _)).trans (R.factor_read_projected I x i)
    · intro v hv _ test
      exact h.elsewhere v hv test _ (Tame.lift_mem _)

theorem ReadMatch.rank_eq {R : A.MarkLift ℓ} {I : Finset Nat.Primes} {x : R.Full I}
    {α : GQ →* Sampling.Cyclic p (d+1)} (h : R.ReadMatch I x α)
    (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) :
    R.rank Orientation.conductor I x = finrank (ZMod p) (Higher.tupleSel E p d (decoded p d α)) :=
  ((R.iff_match I x α).mp h).rank_eq odd hi

end ArrayData.MarkLift
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.iff_match
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.ReadMatch.rank_eq
