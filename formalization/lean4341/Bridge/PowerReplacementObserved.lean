import Bridge.PowerReplacementCoordinates

/-!
# Reading a selected array off actual conductor coordinates

From one actual position of the prescribed full type and width in
each band, extract both the mark and its final local label. The row
test reduces to restrictions on the old sites and does not prescribe
a distribution on the actual final labels.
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
  (R : A.MarkLift ℓ)
variable [Fintype G] {a : ℕ} {X : ℝ} (y : Tame.Coordinates p a G X)

structure Located (v : Fin m → Nat.Primes) : Prop where
  band : ∀ i, v i ∈ (R.levels.band i).primes
  wide : ∀ i, width E p (v i) = 2
  kind : ∀ i, Subgroup.zpowers (PowerLocal.Split.value y.2 (v i)) = R.sub i

namespace Located
variable {R y} {v : Fin m → Nat.Primes} (h : R.Located y v)

include h in
theorem support (i : Fin m) : v i ∈ PowerLocal.Split.support y.2 := by
  apply (PowerLocal.Split.value_ne_one_iff _ _).mp
  intro e
  exact (R.info i).C_ne (by rw [← h.kind i,e]; simp)

include h in
theorem eligible (i : Fin m) : v i ∈ (A.panel i).band.eligible (A.panel i).K := by
  have hv := PowerLocal.Split.value_label y.2 (h.support i)
  rw [Tame.labels,ite_eq_right (PowerLocal.Split.outside _ (h.support i))] at hv
  refine (R.eligible_iff i _).mpr ⟨h.band i,h.wide i,?_⟩
  rw [← h.kind i,Nat.card_zpowers]
  exact (Finset.mem_filter.mp hv).2.2

def row (h : R.Located y v) : A.PrimeRow := fun i => ⟨v i,h.eligible i⟩

def observe (h : R.Located y v) (I : Finset Nat.Primes) : R.Full I :=
  (⟨h.row,fun q => view ℓ y (Frob q.val)⟩,fun i => ⟨PowerLocal.Split.value y.2 (v i),h.kind i⟩)

variable (I : Finset Nat.Primes)

theorem place : R.place I (h.observe I) = v := rfl

theorem selected (i : Fin m) :
    (((R.down I (h.observe I)).1).2 i).val = ℓ (PowerLocal.Split.value y.2 (v i)) := rfl

theorem values (q : ↥(A.domain I h.row)) :
    (R.down I (h.observe I)).2 q = view ℓ y (Frob q.val) := rfl

variable (elsewhere : ∀ q ∉ Set.range v, q ≠ p → bad E p q ∨ 0 < width E p q →
    ℓ (PowerLocal.Split.value y.2 q) = Tame.read A.base.seed q)
  (wild : ∀ g ∈ inertia p, ℓ (Tame.wild y.1 (North.loc p g)) = A.base.seed (North.loc p g))
  (remaining : ∀ q (hq : q ∈ active E p A.base.seed ∨ bad E p q), q ∉ I →
    view ℓ y (Frob q) = A.base.label ⟨q,A.base.covers q hq⟩)

include elsewhere wild remaining in
theorem compatible : R.Compatible I (h.observe I) y :=
  ⟨fun _ => rfl,elsewhere,wild,fun _ => rfl,remaining⟩

include elsewhere wild remaining in
theorem site_match :
    A.SiteMatch Orientation.conductor I (R.down I (h.observe I)).1 (R.down I (h.observe I)).2
      (ℓ.comp (Tame.realize y).val) :=
  (h.compatible I elsewhere wild remaining).site_match

include elsewhere wild in
theorem all_old :
    R.Compatible A.base.kept (h.observe A.base.kept) y :=
  h.compatible A.base.kept elsewhere wild (fun q hq hn => (hn (A.base.covers q hq)).elim)

end Located
end ArrayData.MarkLift
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.Located.observe
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.Located.eligible
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.Located.site_match
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.Located.all_old
