import Bridge.ProcyclicTiltRecordTests
import Bridge.ProcyclicSamplingEffective

/-!
# Every old class and the activation test at a varying current prime
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial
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

variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ}

variable [Fintype ↥(MarkedSpace G X)] (K : Key G p d)

local notation "R₂" => panel p d π E S hp hG hb (X := X)

open ECPoints.Drift ECPoints.PowerLocal.Conditioning
local notation "H₂" => (R₂) K

variable (x : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K))

variable (i : Fin K.m) (y : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K))
    (hy : y ∈ prefixCell p d π E S hp hG hb K x i)
local notation "R₃" => Tree.Ordered.schedule (H₂) x
local notation "N₃" => kwConductor (fixedField x.val.val)
local notation "full₃" => π.comp x.val.val.val
local notation "U₃" => Tree.Ordered.schedule (H₂) y
local notation "q₃" => Schedule.place (U₃) i
local notation "k₃" => Pivot.degree p d π (K.C i)
local notation "ξ₃" => Schedule.prior (R₃) i

include hy in
theorem same_prior : (U₃).prior i = (ξ₃) :=
  (U₃).same_prior (R₃) ((H₂).seed y x) i ((Tree.mem_slice (H₂).disclosed).mp hy)

include hy in
theorem prior_clear (g : GLoc (q₃)) (hg : g ∈ inertia (q₃)) :
    (ξ₃) (North.loc (q₃) g) = 1 := by
  rw [← same_prior p d π E S hp hG hb K x i y hy]
  exact (U₃).prior_trivial i le_rfl _ hg

include hy in
theorem active_iff :
    (H₂).hit i y ↔ Effective p (d+1) (k₃) ((ξ₃) (North.loc (q₃) (North.frob (q₃)))) := by
  change (U₃).decision i ↔ _
  have ord : (U₃).degree i = (k₃) :=
    position_level p d π E S hp hG y.val (draw p d π E S hp hG hb K y) i
  rw [Schedule.decision,ord,same_prior p d π E S hp hG hb K x i y hy]
  rfl

include hy in
theorem unramified_before (u : residualH1 E p) (hu : u ∈ (H₂).space i.val x) :
    restrictAt E p (q₃) u ∈ unramifiedAt E p (q₃) := by
  rw [← (H₂).fixed_space hp hy,Tree.Ordered.space,(H₂).old_mask] at hu
  exact ((stage_old_iff E p (q₃) d _ _ u).mp hu).2

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.same_prior
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.prior_clear
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.active_iff
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.unramified_before
