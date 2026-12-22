import Bridge.ProcyclicTiltApplyPrepared

/-!
# Close both history tests for actual old classes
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
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000


open ECPoints.Exclusion ECPoints.Drift
open ECPoints.Curve.Record (Cycle UnramClass classes)
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ}
variable [Fintype ↥(MarkedSpace G X)] (K : Key G p d)
local notation "H₂" => Tilt.Record.panel p d π E S hp hG hb (X := X) K
variable (x : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K)) (i : Fin K.m)
local notation "R₃" => Tree.Ordered.schedule (H₂) x
local notation "N₃" => kwConductor (fixedField x.val.val)
local notation "r₃" => reduced S (markedCoordinates p hp hG x.val)
local notation "k₃" => PowerLocal.Pivot.degree p d π (K.C i)
local notation "ξ₃" => Schedule.prior (R₃) i
local notation "S₃" => (singleton p ∪ S : PrimeSet)
local notation "a₈" => Intervals.a X (K.band i)
local notation "b₈" => Intervals.b X (K.band i)

open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier
local notation "D₁" => ((Fourier.size p d (Nat.card G)) : ℝ)
local notation "θ₁" => probability p d π (Key.C K i)
variable (ready : BoxReady X (reduced S (markedCoordinates p hp hG x.val)))
    {δ c M : ℝ} {C : Subgroup G} (hi : (residual E p).IsIrreducible)
    (good : GoodSample E p S hp hG d π δ C X x.val)
    {err : ℝ → ℝ} (aff : Affordable ({p} ∪ S) (Nat.card G) c M X err)

variable (n j : ℕ) (hj : j ≤ n) (hd : j ≤ d)
    (H : InertiaType π (K.C i) n j) (eq : PowerLocal.Pivot.degree p d π (K.C i) = j+1)
    (pass : Candidate p d π E S hp hG hb K x i err)

include hd H ready aff in
theorem at_slot {m : ℕ} (z : Fin m → Cycle E p) (hm : m ≤ 2)
    (sup : Modes.Supported E p d K.fixed (ξ₃) z (S₃) (N₃))
    (ok : Trial.Exact E p d n (j+1) (Nat.succ_le_succ hj) K.fixed (ξ₃) z)
    (r : Nat.Primes × G → Prop)
    (rule : ∀ q g, r (q,g) ↔ Modes.gate E p d (j+1) (ξ₃) z true (Harmonic.Frob q))
    (u : ℚ) (hu : (u:ℝ) = 1 / (p.val:ℝ)^(d+1-(j+1)+m))
    (ts : ∀ t ∈ ({a₈,b₈} : Set ℝ),
      RationalRates E p d j n K.fixed (ξ₃) z t (err t)) :
    Interval.Comparison p d π E S X K i r primeMass u (D₁) c M := by
  have hx : ((N₃):ℝ) ≤ X^2 :=
    le_trans (show ((N₃):ℝ) ≤ X from x.val.property) (by nlinarith [ready.large])
  apply Application.compare p d π E S K i j n H (ξ₃) z r hj hd ((R₃).prior_lc i)
    (prior_admits p d π E S hp hG hb K x i).1 hx aff sup hm ok
    (feasible p d π E S hp hG hb K x i ready) u hu rule
  exact fun t ht => ⟨low p d π E S hp hG hb K x i ready ht,ts t ht⟩

include hi aff good pass in
theorem plain : Interval.Plain p d π E S hp hG hb K x i (D₁) c M := by
  obtain ⟨j,n,eq,hj,hd,H⟩ := inertia_order p d π E S hp hG hb K x i
  obtain ⟨q,hne,hq,ht,_,sur⟩ := Trial.pivot p d π E S hp hG hb K x good
  have hu := Trial.probability_order p d π K i
  rw [eq] at hu
  refine ⟨?_,?_⟩
  · have exact' := Trial.exact_of_silent E p d n (j+1) (Nat.succ_le_succ hj) K.fixed (ξ₃)
      (m := 0) Fin.elim0 q hne hq ht (sur i) hp hi (Nat.succ_le_succ hd) linearIndependent_empty_type
    refine at_slot p d π E S hp hG hb K x i good.1 aff n j hj hd H (m := 0)
      Fin.elim0 (by decide) (Modes.no_classes p d π E S hp hG hb K x i) exact' _ ?_ _ ?_
      (fun t h => (pass n H.order j eq t h).1)
    · intro q g
      rw [Slot.hit,eq,Modes.gate,eq_self,true_implies]
      exact ⟨fun h => ⟨h,fun j => Fin.elim0 j⟩,fun h => h.1⟩
    rw [hu]
    push_cast
    rfl
  intro high
  obtain ⟨w⟩ := (H₂).available i x high
  obtain ⟨z,hz,ind⟩ := Trial.cycles_of_witness p d π E S hp hG hb K x i w
  have exact' := Trial.exact_of_silent E p d n (j+1) (Nat.succ_le_succ hj) K.fixed (ξ₃)
    z q hne hq ht (sur i) hp hi (Nat.succ_le_succ hd) ind
  refine ⟨w,z,hz,at_slot p d π E S hp hG hb K x i good.1 aff n j hj hd H z (by decide)
    (Modes.two_classes p d π E S hp hG hb K x i w z hz) exact' _ ?_ _ ?_
    (fun t h => (pass n H.order j eq t h).2 w z hz)⟩
  · intro q g
    rw [Slot.pairHit,Slot.hit,eq,Modes.gate,eq_self,true_implies]
    rfl
  rw [hu]
  push_cast
  rw [pow_add,div_div]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.at_slot
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.plain
