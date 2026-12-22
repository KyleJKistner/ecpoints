import Bridge.ProcyclicTiltApplyPlain
import Bridge.ProcyclicTiltApplyDiagonal

/-!
# All width-one endpoint failures cost one exceptional event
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

open ECPoints.Conductor.Primitive ECPoints.Global.RelativeVariety ECPoints.PowerLocal.Conditioning
local notation "D₁" => ((Fourier.size p d (Nat.card G)) : ℝ)
local notation "S₃" => (singleton p ∪ S : PrimeSet)

variable {D : ℕ} (cap : Modes.degreeCap E p d (Nat.card G) ≤ D) (W : RationalLaw D)
    (hi : (residual E p).IsIrreducible)

include hi in
theorem rare_error (except : rare (fun X (φ : ↥(MarkedSpace G X)) =>
    Exclusion.hit (W.family (S₃) ((Modes.two_le E p d (Nat.card G)).trans cap))
      (Limits.threshold X) (kwConductor (fixedField φ.val)))) :
    ∃ c M : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 0 ≤ M ∧ ∀ C δ,
      rare (Interval.OrdinaryFailure p d π E S hp hG hb C δ (D₁) c M) := by
  obtain ⟨c,M,hc,hc',hm,ev⟩ := cost (S₃) (Nat.card G) W.c W.c_pos D (Nat.cast_nonneg _)
  refine ⟨c,M,hc,hc',hm,?_⟩
  intro C δ
  have fin : ∀ X, Finite ↥(MarkedSpace G X) := fun X =>
    @Finite.of_fintype _ (Tilt.Record.sample p hp hG X)
  apply except.weaken
  filter_upwards [ev,Modes.screened p d π E S hp hG hb cap W] with X num pass
  intro φ
  let _ := Tilt.Record.sample p hp hG X
  rintro ⟨good,_,i,bad⟩
  by_contra safe
  let K := readKey p d π E S hp hG hb φ
  let x := own p d π E S hp hG hb φ
  have tested := pass K x good.1 safe i
  exact bad (plain p d π E S hp hG hb K x i hi good (err := W.error) num
    (candidate p d π E S hp hG hb K x i tested))

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.rare_error
