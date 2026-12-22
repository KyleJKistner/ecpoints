import Bridge.ProcyclicTiltDegreeBound
import Bridge.ProcyclicTiltIdealsSufficient

/-!
# The logarithmic list of levels covers every actual mark
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree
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

open ECPoints.Exclusion.PrimeIdeals ECPoints.Curve.Record
open Module NumberField
local notation "D₀" => Modes.degreeCap E p d (Nat.card G)

variable [Nontrivial G] {g D : ℕ} (size : Nat.card G ≤ g) (W : RationalLaw D)

include size W in
theorem screened (hcap : Modes.degreeCap E p d (Nat.log p.val g) ≤ D) :
    Ideals.Input p d π E S hp hG hb Ideals.rational := by
  let F := W.family (S₃) ((Modes.two_le E p d (Nat.log p.val g)).trans hcap)
  have ha := Application.diagonal p hp hG F Limits.threshold Limits.threshold_top
  have fin : ∀ X, Finite ↥(MarkedSpace G X) := fun X =>
    @Finite.of_fintype _ (Tilt.Record.sample p hp hG X)
  refine ⟨W.c,D,W.c_pos,Nat.cast_nonneg _,ha.weaken ?_⟩
  filter_upwards [Modes.uniform E p d hcap hp (S₃) W] with X main
  intro φ
  let _ := Tilt.Record.sample p hp hG X
  rintro ⟨C,δ,good,_,i,bad⟩
  by_contra safe
  let K := readKey p d π E S hp hG hb φ
  let x := own p d π E S hp hG hb φ
  let R := (Tilt.Record.panel p d π E S hp hG hb K).schedule x
  have ready := good.1
  have hx : (kwConductor (fixedField φ.val) : ℝ) ≤ X^2 :=
    le_trans (show (kwConductor (fixedField φ.val) : ℝ) ≤ X from φ.property)
      (by nlinarith [good.1.large])
  apply bad
  intro n order j hj t ht
  have hn := order_lt p (C := K.C i) order size
  have h₁ := PowerLocal.Pivot.degree_le_height p d π (K.C i) order
  have h₂ := (PowerLocal.Pivot.degree_spec p d π (K.C i)).1
  change PowerLocal.Pivot.degree p d π (K.C i) = j+1 at hj
  rw [hj] at h₁ h₂
  have ht' := Application.low p d π E S hp hG hb K x i ready ht
  have h (m : ℕ) := main _ (prior_admits p d π E S hp hG hb K x i).1 hx safe t ht'
    n hn (j+1) h₁ h₂ K.fixed _ (R.prior_lc i) (m := m)
  exact ⟨fun u _ _ A stable _ => h 0 (by decide) _
      (Modes.no_classes p d π E S hp hG hb K x i) u A stable,
    fun w z hz u _ _ A stable _ => h 2 le_rfl z
      (Modes.two_classes p d π E S hp hG hb K x i w z hz) u A stable⟩

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.screened
