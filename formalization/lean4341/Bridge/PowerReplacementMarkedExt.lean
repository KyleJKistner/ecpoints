import Bridge.PowerReplacementObserved
import Bridge.HaarFiniteInertiaRead

/-!
# Reading selected positions from a marked abelian extension

Criteria on the marked inertia subgroups themselves extract a table.
The final labels are obtained by evaluating the actual projection on
Frobenius lifts, with no independence required for this identity.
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

structure Found (v : Fin m → Nat.Primes) : Prop where
  band : ∀ i, v i ∈ (R.levels.band i).primes
  wide : ∀ i, width E p (v i) = 2
  kind : ∀ i, Marked.inertiaImage (galEquiv φ.val) (v i) = R.sub i

namespace Found
variable {R φ} {v : Fin m → Nat.Primes} (h : R.Found φ v)

include h in
theorem away (i : Fin m) : v i ≠ p := fun e => R.levels.good i _ (h.band i) (.inl e)

include h in
theorem read_kind (hG : IsPGroup p.val G) (i : Fin m) :
    Subgroup.zpowers (Tame.read φ.val.val (v i)) = R.sub i := by
  rw [← h.kind i,marked_inertiaImage_eq]
  exact (Tame.inertia_eq_zpowers_read p _ (h.away i) hG φ.val.val (Tame.marked_lc φ.val)).symm

variable (odd : 3 ≤ p.val) (hG : IsPGroup p.val G)

include h in
theorem located : R.Located (Tame.markedCoordinates p odd hG φ) v where
  band := h.band
  wide := h.wide
  kind i := by
    rw [← Tame.read_value _ (h.away i),Tame.realize_marked]
    exact h.read_kind hG i

def extract (h : R.Found φ v) (odd : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (I : Finset Nat.Primes) := (h.located odd hG).observe I

variable (I : Finset Nat.Primes)

theorem projected :
    view ℓ (Tame.markedCoordinates p odd hG φ) = ℓ.comp φ.val.val := by
  rw [view,Tame.realize_marked]
  rfl

theorem label (i : Fin m) :
    ((h.extract odd hG I).2 i).val = Tame.read φ.val.val (v i) := by
  change PowerLocal.Split.value (Tame.markedCoordinates p odd hG φ).2 (v i) = _
  rw [← Tame.read_value _ (h.away i),Tame.realize_marked]
  rfl

theorem final_value (q : ↥(A.domain I (h.extract odd hG I).1.1)) :
    (h.extract odd hG I).1.2 q = ℓ (φ.val.val (Frob q.val)) :=
  DFunLike.congr_fun (projected (ℓ := ℓ) (φ := φ) odd hG) _

variable (elsewhere : ∀ q ∉ Set.range v, q ≠ p → bad E p q ∨ 0 < width E p q →
    ℓ (Tame.read φ.val.val q) = Tame.read A.base.seed q)
  (wild : ∀ g ∈ inertia p, ℓ (φ.val.val (North.loc p g)) = A.base.seed (North.loc p g))
  (remaining : ∀ q (hq : q ∈ active E p A.base.seed ∨ bad E p q), q ∉ I →
    ℓ (φ.val.val (Frob q)) = A.base.label ⟨q,A.base.covers q hq⟩)

include elsewhere wild remaining in
theorem read_match : R.ReadMatch I (h.extract odd hG I) (ℓ.comp φ.val.val) where
  lc := (Tame.marked_lc φ.val).comp ℓ
  selected i := congrArg ℓ (h.label odd hG I i).symm
  elsewhere := elsewhere
  wild := wild
  values q := (h.final_value odd hG I q).symm
  remaining := remaining

include elsewhere wild remaining in
theorem site_match :
    A.SiteMatch Orientation.conductor I (R.down I (h.extract odd hG I)).1
      (R.down I (h.extract odd hG I)).2 (ℓ.comp φ.val.val) :=
  (R.iff_match I _ _).mp (h.read_match odd hG I elsewhere wild remaining)

include elsewhere wild remaining in
theorem rank_eq (hi : (residual E p).IsIrreducible) :
    R.rank Orientation.conductor I (h.extract odd hG I) =
      finrank (ZMod p) (Higher.tupleSel E p d (decoded p d (ℓ.comp φ.val.val))) :=
  (h.read_match odd hG I elsewhere wild remaining).rank_eq odd hi

end Found
end ArrayData.MarkLift
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.Found.located
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.Found.label
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.Found.final_value
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.Found.site_match
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.Found.rank_eq
