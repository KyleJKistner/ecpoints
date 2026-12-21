import Bridge.PowerThinLaw

/-!
# Lower bounds for all occupied prime counts at the observed scale

The event uses the original grid at X, even after removing wild and
excluded factors. It holds simultaneously at every occupied position.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4800

namespace ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Function Filter
open scoped Classical Topology

namespace Thin

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {X Y : ℝ}

def all_occupied (X : ℝ) (x : Sample G S Y) : Prop :=
  ∀ i ∈ Box.occupied X x, enough X i

theorem hit_of_failure (hx : 1 < X) (x : Sample G S Y) (bad : ¬all_occupied X x) :
    hits X x.1.val := by
  unfold all_occupied at bad
  push Not at bad
  obtain ⟨i,hi,small⟩ := bad
  obtain ⟨hr,q,hq,hint⟩ := (Box.mem_occupied X x).mp hi
  exact ⟨i,hr,q,(mem_light hx hr q).mpr ⟨small,hint⟩,(Box.support_iff_dvd x q).mp hq⟩

variable [Nontrivial G] (p : Nat.Primes) (T : PrimeSet) (hp : 3 ≤ p.val)
  (hG : IsPGroup p.val G)

theorem marked :
    rare (fun X (φ : ↥(MarkedSpace G X)) =>
      ¬all_occupied X (reduced T (markedCoordinates p hp hG φ))) := by
  apply marked_outer_negligible p T hp hG (fun X _ x => ¬all_occupied X x)
  intro c hc
  have h : rare (fun Y (x : Sample G ({p} ∪ T) Y) => hits (c * Y) x.1.val) :=
    sample_cut G _ (fun Y => hits (c * Y)) (fixed_event G _ hc hits (event G _))
  apply h.weaken
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
  exact fun x hbad => hit_of_failure (hY.trans_le
    (le_mul_of_one_le_left (zero_lt_one.trans hY).le hc)) x hbad

end Thin
end ECPoints.Conductor.HaarFinite.Tame
#print axioms ECPoints.Conductor.HaarFinite.Tame.Thin.marked
