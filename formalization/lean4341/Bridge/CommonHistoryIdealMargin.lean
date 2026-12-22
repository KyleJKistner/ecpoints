import Bridge.CommonHistoryIdealScreen
/-!
# Rational versions of Uniform margin on actual marked primes, allowing collision failures
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Reef North
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Curve
open Selmer Selmer.Primitive Selmer.SwitchRing ReadRing DualNumber TrivSqZeroExt ResidualRows Matrix
open scoped Classical Fin.CommRing ECPoints.Tate


open ECPoints.Global.Prime.Excision
open Selmer.SwitchRing.Frame (Two)
open ECPoints.Global.RelativeVariety Residues ECPoints.PrimePowerSwitch
open Selmer.SwitchRing.Frame.Arithmetic
open CommonHistory
open scoped Topology

namespace PairSchedule

attribute [local instance] arrayStar ReadRing.finite ReadRing.module_finite

variable {p : Nat.Primes} {k j l d : ℕ} {I : Type}
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : ProfileChar p k)
    (place : Fin j × Fin l ↪ I) (q : Fin j × Fin l) (r : Fin j × Fin l → ℕ)
    (U : Finset Nat.Primes) (η : ↥(earlier r q) → ProfileChar p k)
    (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
    (odd : 2 < p.val)


namespace Packet

variable {E χ place q r U η b odd} (a : Packet E χ place q r U η b odd)


open ECPoints.Curve.Record Marking FrobeniusAverage
open ECPoints.PowerLocal.Replacement
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic (tameReading)
variable {G : Type} [CommGroup G] [Fintype G] {C : Subgroup G}
    {n : ℕ} {ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))}
    (T : InertiaType ℓ C n k) (hk : k ≤ n)
    (B : Finset Nat.Primes) (z : B → Multiplicative (ZMod (p.val ^ (k+1))))
    (base : Finset Nat.Primes) (hp : p ∈ base) (hb : B ⊆ base)
    (rep : (ZMod (p.val ^ (n+1)))ˣ → North.GQ)
    (sec : ∀ u, level p n (rep u) = u)
    (x y : ℝ)
local notation "Ψ" => Kummer.labels p n (k+1) (Nat.succ_le_succ hk) B
local notation "Z₀" => freeze (p := p) (k := k) B z
local notation "A₀" => trials a n B hk Z₀ rep base x y
local notation "L₀" => slot E p k ℓ C B z base x y

variable {v : Nat.Primes} {α : ProfileChar p k} (A : Auxiliary E p k B z v α)
    (V : ResidualMatrix p d)
local notation "Y₀" => goal a v (-(inertiaValue α v)) 1 V
local notation "W₀" => winning a n B hk Z₀ rep base Y₀ x y

variable (avoid : Finset Nat.Primes) (pa : p ∈ avoid) (ba : B ⊆ avoid)
local notation "Ω₀" => trials a n B hk Z₀ rep avoid x y
local notation "W₁" => winning a n B hk Z₀ rep avoid Y₀ x y
local notation "Ω₁" => slot E p k ℓ C B z avoid x y
local notation "Δ₁" => Finset.filter (advances a ℓ α v V) Ω₁

open ECPoints.Curve.Sampling.Moments.Counts.Harmonic (primeMass portionOf)
include T hk A pa ba in
/-- The denominator includes every prime Marking.slot permits outside
base, with all allowed group generators. We charge every draw in avoid,
even if some of those marked primes would satisfy the matrix test. -/
theorem rational_physical_margin
    (bad : ∀ t, ECPoints.Statement.IsBadPrime E p t → t ∈ avoid)
    (hu : ∀ w ∈ priorSupport E χ ∅ U, w ∈ avoid) (hv : v ∈ avoid)
    (hi : (Curve.residual E p).IsIrreducible) (wit : InertiaWitnesses E η)
    (shape : Shape j V) {d₀ : ℕ} (hd : Nat.card a.record.Q ≤ d₀)
    {e₁ e₂ : ℝ} (hxy : x ≤ y) (hl : a.rational_endpoint n B x e₁) (hr : a.rational_endpoint n B y e₂)
    (hm : 0 < primeMass y - primeMass x)
    (budget : (2*(d₀:ℝ)+1)*((p.val:ℝ)^(k+1))^B.card*grossError p n avoid e₁ e₂ ≤
      primeMass y - primeMass x) :
    0 < ((Δ₁).card:ℝ) ∧ ((L₀).card:ℝ) ≤ 2*(d₀:ℝ)*((Δ₁).card:ℝ) := by
  choose r' sec' using level_onto p n

  have he := a.rational_trials_error n B hk Z₀ r' sec' avoid pa ba hu hxy hl hr
  have hw := a.rational_winning_error n B hk Z₀ r' sec' avoid pa ba hu hxy hl hr Y₀
  let loss : ℝ := Nat.totient (p.val ^ (n+1)) * (avoid.card:ℝ)
  have hloss : 0 ≤ loss := by dsimp [loss]; positivity
  have hg : |(((a.trials n B hk Z₀ r' avoid x y).card:ℝ) + loss) -
      (primeMass y - primeMass x)*portionOf (a.condition Ψ Z₀)| ≤
      grossError p n avoid e₁ e₂ := by
    rw [add_sub_right_comm]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg hloss]
    exact add_le_add_left he _
  have hZ := a.goal_hermitian A.quiet (marked_split A) (-inertiaValue α v) 1 shape
  obtain ⟨pos,upper⟩ := a.success_margin n B hk Z₀ hi wit hZ hd hm
    ((abs_nonneg _).trans hg) budget hg (hw.trans (le_add_of_nonneg_right hloss))
  have hi' := Nat.cast_le (α := ℝ) |>.mpr
    (a.win_bound T hk B z r' sec' x y A V avoid pa ba bad hv)
  have hc := Nat.cast_le (α := ℝ) |>.mpr
    (a.slot_count T hk B z base r' sec' x y avoid pa ba)
  push_cast at hc
  exact ⟨pos.trans_le hi',hc.trans (upper.trans (mul_le_mul_of_nonneg_left hi' (by positivity)))⟩

#print axioms rational_physical_margin

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
