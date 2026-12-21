import Bridge.ProcyclicTiltEndpointPairs

/-!
# Ordinary and arbitrary centers for the closed cumulative pair counts
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval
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
    (X : ℝ) (K : Key G p d) (i : Fin K.m)

variable (r : Nat.Primes × G → Prop)
local notation "U₅" => Slot.choices p d π E S X K i
local notation "a₈" => Intervals.a X (K.band i)
local notation "b₈" => Intervals.b X (K.band i)

local notation "N₉" => cumulative p d π E S K i (fun _ => True)
local notation "F₉" => cumulative p d π E S K i r
variable {D c M γ : ℝ} (μ : ℝ → ℝ) (u : ℚ)

/-- Both sides test precisely the vectors fixed by the record. The
denominator can occur with density as small as a whole radical fibre. -/
def Comparison (D c M : ℝ) : Prop :=
  ∃ τ B : ℝ, 0 < τ ∧ 1 ≤ D * (p.val : ℝ)^((d+1)*K.fixed.card) * B ∧
    ∀ t ∈ ({(a₈),(b₈)} : Finset ℝ),
      |τ * (N₉) t - μ t * B| ≤ M * Thin.allowance c X t ∧
      |τ * (F₉) t - μ t * ((u:ℝ)*B)| ≤ M * Thin.allowance c X t

theorem scale_comparison (large : 1 < X) (idx : K.band i ∈ Intervals.indices X)
    (growth : γ * ((b₈) - (a₈)) / Real.log X ≤
      Real.log X * μ (b₈) - Real.log X * μ (a₈))
    (h : Comparison p d π E S X K i r μ u D c M) :
    Estimates X (a₈) (b₈) p.val D c M γ K.fixed.card (d+1) (U₅) r u := by
  obtain ⟨τ,B,ht,hb,err⟩ := h
  obtain ⟨_,pos,le,_⟩ := Replacement.Split.endpoints large idx
  have ha := (zero_lt_one.trans pos).le
  have hl := Real.log_pos large
  refine ⟨Real.log X * τ,B,(fun t => Real.log X * μ t),
    (fun t => Real.log X * (τ * (N₉) t)),(fun t => Real.log X * (τ * (F₉) t)),
    mul_pos hl ht,hb,growth,?_,?_,?_,?_⟩
  · rw [← mul_sub,← mul_sub,count_diff _ _ _ _ _ _ _ _ _ ha le,filter_true,mul_assoc]
  · rw [← mul_sub,← mul_sub,count_diff _ _ _ _ _ _ _ _ _ ha le,mul_assoc]
  · intro t ht
    rw [mul_assoc]
    exact Thin.scale_error large (err t ht).1
  · intro t ht
    rw [mul_assoc]
    exact Thin.scale_error large (err t ht).2

theorem of_ordinary (large : 1 < X) (idx : K.band i ∈ Intervals.indices X)
    (thin : Thin.enough X (K.band i))
    (h : Comparison p d π E S X K i r primeMass u D c M) :
    Estimates X (a₈) (b₈) p.val D c M 1 K.fixed.card (d+1) (U₅) r u :=
  scale_comparison p d π E S X K i r primeMass u large idx
    (by rw [one_mul]; exact Thin.growth large thin) h

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.Comparison
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.scale_comparison
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.of_ordinary
