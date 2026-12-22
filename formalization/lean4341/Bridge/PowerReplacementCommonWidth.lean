import Bridge.PowerReplacementCommonLaw
import Bridge.ProcyclicTiltDegreeUniform

/-!
# Ordinary prime ideals at every prior width-one exposure

This repeats the selection in Degree.screened with just the rational
tests derived from IdealLaw.uniform. The same family can be used
simultaneously for the switch trials.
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

open ECPoints.Conductor.Primitive ECPoints.Global.RelativeVariety ECPoints.PowerLocal.Conditioning
open ConductorBands.SilentBand
open Selmer.Support
variable
    (sur : Function.Surjective π) (hi : (residual E p).IsIrreducible)
    (hf : Function.Surjective (residual E p).asGroupHom)


local notation "S₃" => (singleton p ∪ S : PrimeSet)


open ECPoints.Exclusion.PrimeIdeals ECPoints.Curve.Record

variable (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    [Nontrivial G] {g D : ℕ} (size : Nat.card G ≤ g) (W : IdealLaw D)

include size W in
theorem screened_ideal (hcap : Modes.degreeCap E p d (Nat.log p.val g) ≤ D) :
    Ideals.Input p d π E S hp hG hb Ideals.rational := by
  let b := Nat.log p.val g
  have hD := (Modes.two_le E p d b).trans hcap
  have hu := W.uniform (S₃) hD (Kummer.linearField E p)
    (fun n => (Split.lower_galois E p n).1) (fun n => (Split.lower_galois E p n).2) b
  have ha := Application.diagonal p hp hG (W.family (S₃) hD) Limits.threshold Limits.threshold_top
  have fin : ∀ X, Finite ↥(MarkedSpace G X) := fun X =>
    @Finite.of_fintype _ (Tilt.Record.sample p hp hG X)
  refine ⟨W.c,W.factor (S₃),W.c_pos,W.factor_nonneg _,ha.weaken ?_⟩
  filter_upwards [hu] with X main
  intro φ
  let _ := Tilt.Record.sample p hp hG X
  rintro ⟨_,_,good,_,i,bad⟩
  by_contra safe
  let K := readKey p d π E S hp hG hb φ
  let x := own p d π E S hp hG hb φ
  let R := (Tilt.Record.panel p d π E S hp hG hb K).schedule x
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
  have ht' := Application.low p d π E S hp hG hb K x i good.1 ht
  have run := main n hn _ (prior_admits p d π E S hp hG hb K x i).1 hx safe t ht'
  have test {m : ℕ} (hm : m ≤ 2) (z : Fin m → Cycle E p)
      (hs : Modes.Supported E p d K.fixed (R.prior i) z (S₃) (kwConductor (fixedField φ.val))) :
      Ideals.modes p d π E S hp hG hb K x i
        (Ideals.rational W.c (W.factor (S₃))) n j z t := by
    intro u _ _
    apply run _ ((Modes.degree E p d n (j+1) K.fixed u _ z (R.prior_lc i)
      h₁ hn hm h₂).trans hcap)
    · intro J le hJ
      exact Modes.descent E p d n (j+1) K.fixed u _ z (R.prior_lc i) h₁ le
        (by rw [hJ]; exact Nat.not_dvd_of_pos_of_lt (by decide) hp)
    intro J _ le
    exact Modes.support E p d n (j+1) K.fixed u _ z (R.prior_lc i)
      h₁ hn hm h₂ hcap hs le
  exact ⟨test (by decide) _ (Modes.no_classes p d π E S hp hG hb K x i),
    fun w z hz => test le_rfl z (Modes.two_classes p d π E S hp hG hb K x i w z hz)⟩

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.screened_ideal
