import Bridge.CommonHistoryScreen
import Bridge.CommonHistoryCover
import Bridge.CommonHistoryBudget

/-!
# A uniform success margin for all screened prefixes
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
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


open OAI.NumberTheory.RankCircuits
open ECPoints.Curve.Record
open Module IntermediateField
variable (n : ℕ)
local notation "C₀" => cut (level p n)
local notation "L₀" => Kummer.linearField E p n
local notation "M₀" => a.observedField n

open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open FrobeniusAverage
local notation "R₀" => OldRing p r q

variable (B : Finset Nat.Primes) (hk : k ≤ n)
    (z : Kummer.Labels B (p.val ^ (k+1)))
    (rep : (ZMod (p.val ^ (n+1)))ˣ → North.GQ)
    (sec : ∀ u, level p n (rep u) = u)
    (avoid : Finset Nat.Primes) (hp : p ∈ avoid) (hb : B ⊆ avoid)
    (hu : ∀ v ∈ priorSupport E χ ∅ U, v ∈ avoid)
    {x y e₁ e₂ : ℝ} (hxy : x ≤ y)

local notation "Ψ" => Kummer.labels p n (k+1) (Nat.succ_le_succ hk) B
local notation "V₀" => observations a Ψ
local notation "Y₀" => FrobeniusAverage.marks (window x y avoid) Frob
    (BaseGal p n) rep (MonoidHom.rangeRestrict V₀)

open ECPoints.Exclusion ECPoints.PowerLocal
open Filter NumberField

variable {D : ℕ} (W : RationalLaw D) (S : Finset Nat.Primes) (hD : 2 ≤ D)
    (g d₀ : ℕ) (C : ℝ)

structure IntervalReady (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (X : ℝ) : Prop where
  screened : Packet.screened W S hD g E p X
  fits : TrialBudget.Fits p W g d₀ (TrialBudget.charge S) C X
  large : 1 ≤ Real.log X

local notation "H" => Intervals.a
local notation "J₀" => Intervals.b


/-- X is chosen uniformly before the prefix, the schedule, the
labels, the orientation representatives or the desired matrix. -/
theorem uniform_ready (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) :
    ∀ᶠ X : ℝ in atTop, IntervalReady W S hD g d₀ C E p X := by
  filter_upwards [eventually_screened W S hD g E p,
    TrialBudget.fits p W g d₀ (C := C) (TrialBudget.charge_pos S),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hx ht hl
  exact ⟨hx,ht,hl⟩

include sec hp hb hu in
theorem uniform_margin {X : ℝ} (ready : IntervalReady W S hD g d₀ C E p X)
    (hn : n < g) (hs : p ∈ S) (hcap : modeCap p n k (Nat.card a.record.Q) ≤ D)
    {P : ℕ} (pos : 0 < P) (cap : (P : ℝ) ≤ X ^ 2)
    (safe : ¬Exclusion.hit (W.family S hD) (Limits.threshold X) P)
    (cover : ∀ v ∈ avoid, v ∈ S ∨ v.val ∣ P)
    {i : ℕ} (enough : Tame.Thin.enough X i)
    (small : (B.card:ℝ) ≤ Real.log (Real.log X) ^ 2 + C)
    (base : Finset Nat.Primes) (old : base ⊆ avoid)
    (hi : (Curve.residual E p).IsIrreducible)
    (wit : InertiaWitnesses E η) {Z : Matrix (Fin d) (Fin d) R₀} (hz : Zᴴ = Z)
    (hd : Nat.card a.record.Q ≤ d₀) :
    0 < ((a.winning n B hk z rep avoid Z (H X i) (J₀ X i)).card:ℝ) ∧
      ((a.trials n B hk z rep base (H X i) (J₀ X i)).card:ℝ) ≤
        2*(d₀:ℝ)*((a.winning n B hk z rep avoid Z (H X i) (J₀ X i)).card:ℝ) := by
  have he {t : ℝ} (ht : Selected.lower X ≤ t) : a.endpoint n B t (W.error t) :=
    a.screened_endpoint n W S hD g B ready.screened hn hs hcap pos cap safe
      (fun v hv => cover v (hb hv)) (fun v hv => cover v (hu v hv)) ht hk
  obtain ⟨hm,budget⟩ := ready.fits i n k B avoid enough hn hk small
    (TrialBudget.exposed S ready.large avoid pos cap cover)
  have h₁ := TrialBudget.size X i
  have h₂ := TrialBudget.width X i
  exact a.gross_margin n B hk z rep sec avoid hp hb hu h₂ base old
    (he h₁) (he (h₁.trans h₂)) hi wit hz hd hm budget

#print axioms uniform_ready
#print axioms uniform_margin

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
