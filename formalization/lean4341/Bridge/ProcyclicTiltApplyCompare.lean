import Bridge.ProcyclicTiltApplyCorrect
import Bridge.ProcyclicTiltFourierPositive
import Bridge.ProcyclicTiltFourierRatio
import Bridge.ProcyclicTiltEndpointOrdinary

/-!
# One shared positive main term for each actual pair of endpoint estimates
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application
open Filter Finset
open scoped Topology Classical



open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier
open ECPoints.Exclusion ECPoints.PowerLocal.Conditioning
open ECPoints.Curve.Record (Cycle UnramClass classes)
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000


variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (K : Key G p d) (i : Fin K.m) (j n : ℕ)
    (H : InertiaType π (K.C i) n j)
    (ξ : GQ →* Sampling.Cyclic p (d+1)) {m : ℕ} (z : Fin m → Cycle E p)
    (test : Bool) (r : Nat.Primes × G → Prop)
    (rule : ∀ q g, r (q,g) ↔ Modes.gate E p d (j+1) ξ z test (Harmonic.Frob q))
    (S' : PrimeSet) (le : ({p} ∪ S : PrimeSet) ⊆ S') (t : ℝ)
local notation "α₀" => Key.labels K i
local notation "J₀" => Key.C K i
local notation "S₀" => (singleton p ∪ S : PrimeSet)
local notation "Y₁" => markedPairs E p d j n ξ z test S' t (Key.C K i)
local notation "f₁" => tameReading p d π (Key.fixed K)
local notation "q₁" => Interval.below p d π E S K i r t
local notation "N₁" => Interval.cumulative p d π E S K i r t

variable (hj : j ≤ n) (hd : j ≤ d)
    (ι : Sampling.Cyclic p (j+1) →* Sampling.Cyclic p (d+1)) (inj : Function.Injective ι)
    (lc : IsLocallyConstant ξ) {X c M : ℝ} {P : ℕ} {err : ℝ → ℝ}
    (pos : 0 < P) (cap : (P : ℝ) ≤ X^2) (aff : Affordable ({p} ∪ S) (Nat.card G) c M X err)
    (sup : Modes.Supported E p d K.fixed ξ z ({p} ∪ S) P)
local notation "β₀" => predicted E p d j n (Key.fixed K) ι hj ξ z
local notation "Z₀" => omitSet (S₀) P
local notation "A₁" => (Nat.card G : ℝ)
local notation "L₁" => TrialBudget.charge (S₀) * Real.log X

local notation "D₁" => ((Fourier.size p d (Nat.card G)) : ℝ)
local notation "a₈" => Intervals.a X (K.band i)
local notation "b₈" => Intervals.b X (K.band i)

def Feasible : Prop :=
  ∃ (q : Nat.Primes) (g : Generator (K.C i)),
    q ≠ p ∧ q ∉ K.fixed ∧ MarkedData.width E p q = 1 ∧
    orderOf g.val ∣ q.val-1 ∧ (f₁) (q,g.val) = (α₀)

include H hj hd lc pos cap aff sup in
theorem compare (hm : m ≤ 2) (exact' : Trial.Exact E p d n (j+1) (Nat.succ_le_succ hj) K.fixed ξ z)
    (feas : Feasible p d π E K i) (u : ℚ)
    (hu : (u:ℝ) = 1 / (p.val:ℝ)^(d+1-(j+1)+m))
    (matchTest : ∀ q g, r (q,g) ↔ Modes.gate E p d (j+1) ξ z true (Harmonic.Frob q))
    (tests : ∀ t ∈ ({a₈,b₈} : Set ℝ), Selected.lower X ≤ t ∧
      RationalRates E p d j n K.fixed ξ z t (err t)) :
    Interval.Comparison p d π E S X K i r primeMass u (D₁) c M := by
  obtain ⟨ι,inj⟩ := Fourier.inclusion p d j n π H
  let B := Fourier.predicted E p d j n K.fixed ι hj ξ z false (α₀)
  obtain ⟨q,g,hne,away,hw,div,read⟩ := feas
  rw [H.order_eq g] at div
  refine ⟨1,B,one_pos,mass_lower E p d j n π K.fixed ι inj H hj ξ z (α₀) div hne away
    (order_le p d π K i j n H) hd hm exact' g read hw,?_⟩
  intro t ht
  obtain ⟨ht',rates⟩ := tests t (by simpa only [Finset.mem_insert,Finset.mem_singleton,
    Set.mem_insert_iff,Set.mem_singleton_iff] using ht)
  rw [one_mul,one_mul]
  have ratio' : predicted E p d j n K.fixed ι hj ξ z true (α₀) = (u:ℝ) * B := by
    rw [hu]
    exact ratio E p d j n K.fixed ι hj ξ z (α₀) exact'
  rw [← ratio']
  refine ⟨?_,cumulative_error p d π E S K i j n H ξ z true r matchTest t hj hd ι inj lc
    pos cap aff sup ht' rates⟩
  apply cumulative_error p d π E S K i j n H ξ z false (fun _ => True) _ t hj hd ι inj lc
    pos cap aff sup ht' rates
  exact fun _ _ => ⟨(fun _ h => by cases h),fun _ => trivial⟩

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.Feasible
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.compare
