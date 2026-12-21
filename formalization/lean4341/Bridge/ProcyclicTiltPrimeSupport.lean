import Bridge.ProcyclicTiltRecordModulus

/-!
# Ramification at an arbitrary arithmetic prefix
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000

open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record

open ECPoints.Global.NorthBridge.MarkedData

variable {p : Nat.Primes} {d : ℕ}
    {α : GQ →* Sampling.Cyclic p (d+1)} {I : Type} [Fintype I] [LinearOrder I]
    (A : Schedule p d α I) (i : I)

theorem prior_on_exposed (q : Nat.Primes) (hq : q ∉ A.remaining (Set.Iio i))
    (g : GLoc q) (hg : g ∈ inertia q) :
    A.prior i (North.loc q g) = α (North.loc q g) := by
  by_cases h : q ∈ Set.range A.place
  · obtain ⟨j,rfl⟩ := h
    have hj : j < i := of_not_not fun e => hq ((A.mem_remaining _ _).mpr e)
    rw [A.on_inertia j g hg,Schedule.prior,Schedule.portion,MonoidHom.mul_apply,
      A.off j g hg,one_mul,MonoidHom.finsetProd_apply,
      prod_eq_single_of_mem j (mem_filter.mpr ⟨mem_univ _,hj⟩)]
    exact fun k _ ne => A.supported k _ (fun e => ne (A.distinct e.symm)) g hg
  exact (A.portion_away _ h g hg).trans (A.off_schedule h g hg).symm

theorem prior_support (q : Nat.Primes) :
    ramified q (A.prior i) ↔ ramified q α ∧ q ∉ A.remaining (Set.Iio i) := by
  constructor
  · rintro ⟨g,hg,ne⟩
    have hn : q ∉ A.remaining (Set.Iio i) := by
      rintro ⟨j,hj,rfl⟩
      exact ne (A.prior_trivial i (le_of_not_gt hj) g hg)
    refine ⟨⟨g,hg,?_⟩,hn⟩
    rw [MonoidHom.comp_apply,← prior_on_exposed A i q hn g hg]
    exact ne
  · rintro ⟨⟨g,hg,ne⟩,hn⟩
    refine ⟨g,hg,?_⟩
    rw [MonoidHom.comp_apply,prior_on_exposed A i q hn g hg]
    exact ne

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (hp : 3 ≤ p.val)

include hp in
theorem old_unramified (u : residualH1 E p) (hu : u ∈ stage E p d α (A.remaining (Set.Iio i)))
    (q : Nat.Primes) (hb : ¬bad E p q) (hr : ¬ ramified q (A.prior i)) :
    restrictAt E p q u ∈ unramifiedAt E p q := by
  rw [← stage_inactive E p q d α A.constant hp (A.remaining (Set.Iio i)) hb
    (fun h => hr ((prior_support A i q).mpr ⟨h.1.1.2.1,h.2⟩))]
  exact (mem_stage E p d α _ u).mp hu q

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.prior_on_exposed
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.prior_support
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.old_unramified
