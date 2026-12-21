import Bridge.ProcyclicHarmonicStable

/-!
# Actual attained residual matrices over the cyclotomic base

The kernel of the cyclotomic projection is identified with the
attained special-linear subgroup. The proof requires no full-image
hypothesis.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter Finset
open scoped Topology Classical


open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Curve ECPoints.Curve.Record OAI.NumberTheory.RankCircuits.XL
open ECPoints.Global.NorthBridge MarkedData
open Reef
open ECPoints.Curve.Record.Kummer

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (n : ℕ)
local notation "J" => MonoidHom.range (Curve.joint E p (level p n))
local notation "Lin" => LinearImage E p n
local notation "Tag" => (ZMod (p.val ^ (n+1)))ˣ
local notation "H" => MonoidHom.ker (projection E p n)

theorem projection_onto : Function.Surjective (projection E p n) := by
  intro a
  obtain ⟨g,hg⟩ := level_onto p n a
  exact ⟨(Curve.joint E p (level p n)).rangeRestrict g,hg⟩

def restrictBase (u : BaseGal p n) : (H) :=
  ⟨(Curve.joint E p (level p n)).rangeRestrict u.val,by
    have h := u.property
    change u.val ∈ (cut (level p n)).fixingSubgroup at h
    rw [cut_fixing _ (level_lc p n)] at h
    exact MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp h)⟩

theorem restrictBase_onto : Function.Surjective (restrictBase E p n) := by
  rintro ⟨x,hx⟩
  obtain ⟨g,rfl⟩ := (Curve.joint E p (level p n)).rangeRestrict_surjective x
  exact ⟨toBase p n ⟨g,MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hx)⟩,rfl⟩

theorem restrictBase_eq (u v : BaseGal p n) :
    restrictBase E p n u = restrictBase E p n v ↔ special E p n u = special E p n v := by
  rw [special_iff]
  constructor
  · intro h
    exact congrArg (fun x : (H) => x.val.val.1.val) h
  · intro h
    refine Subtype.ext (Subtype.ext (Prod.ext (Units.ext h) ?_))
    exact (MonoidHom.mem_ker.mp (restrictBase E p n u).property).trans
      (MonoidHom.mem_ker.mp (restrictBase E p n v).property).symm


def baseEquiv : (Lin) ≃ (H) where
  toFun a := restrictBase E p n (Classical.choose a.property)
  invFun b := (special E p n).rangeRestrict ((restrictBase_onto E p n b).choose)
  left_inv a := by
    apply Subtype.ext
    exact ((restrictBase_eq E p n _ _).mp
      ((restrictBase_onto E p n (restrictBase E p n (Classical.choose a.property))).choose_spec)).trans
      (Classical.choose_spec a.property)
  right_inv b := by
    refine Eq.trans ?_ (restrictBase_onto E p n b).choose_spec
    exact (restrictBase_eq E p n _ _).mpr
      (Classical.choose_spec ((special E p n).rangeRestrict
        (restrictBase_onto E p n b).choose).property)

theorem base_width (v : (Lin)) (d : ℕ) :
    checkWidth E p n d (baseEquiv E p n v).val ↔ Gamma.dim p v.val = d := by
  have eq : special E p n (Classical.choose v.property) = v.val :=
    Classical.choose_spec v.property
  rw [← eq]
  rfl

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.projection_onto
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.restrictBase_onto
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.restrictBase_eq
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.baseEquiv
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.base_width
