import Bridge.CommonHistoryProbability

/-!
# Uniform mode endpoints and the marked conditional success margin
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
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


/-- If the two endpoint counts have absolute error at most e relative
to the same prime mass, the prescribed trial has conditional probability
at least 1/(2D). The only dependence on the growing label set is N. -/
theorem margin {C S μ e D N c s : ℝ} (hμ : 0 < μ) (_he : 0 ≤ e)
    (hD : 1 ≤ D) (hN : 0 < N) (budget : (2*D+1)*N*e ≤ μ)
    (low : 1 ≤ D*N*s) (rel : c ≤ D*s)
    (den : |C - μ*c| ≤ e) (num : |S - μ*s| ≤ e) :
    0 < S ∧ C ≤ 2*D*S := by
  have hd : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hs : 0 < s := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one low)
    (mul_nonneg hd.le hN.le)
  have h : (2*D+1)*e ≤ D*(μ*s) := by
    apply le_of_mul_le_mul_left _ hN
    calc
      _ = (2*D+1)*N*e := by ring
      _ ≤ μ := budget
      _ ≤ μ*(D*N*s) := le_mul_of_one_le_right hμ.le low
      _ = _ := by ring
  obtain ⟨_,h₁⟩ := abs_le.mp den
  obtain ⟨h₂,_⟩ := abs_le.mp num
  constructor
  · by_contra! h₃
    have ht := mul_le_mul_of_nonneg_left (show μ*s ≤ e by linarith) hd.le
    have h₀ : 0 < e := (mul_pos hμ hs).trans_le (by linarith)
    nlinarith [mul_pos hd h₀]
  · linarith [mul_le_mul_of_nonneg_left rel hμ.le,
      mul_le_mul_of_nonneg_left h₂ hd.le]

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
open NumberField
variable (B : Finset Nat.Primes) (u : Nat.Primes → ℕ)
local notation "F₀" => Mode.field p (k+1) B u (a.observedField n)

variable (S : Finset Nat.Primes) (hp : p ∈ S)
    {D P : ℕ} (hD : modeCap p n k (Nat.card a.record.Q) ≤ D)
    (hB : ∀ v ∈ B, v ∈ S ∨ v.val ∣ P)
    (hU : ∀ v ∈ priorSupport E χ ∅ U, v ∈ S ∨ v.val ∣ P)

include hD hB hU hp in
theorem mode_errors (hk : k ≤ n) {t e : ℝ}
    (h : ∀ K : IntermediateField ℚ QB, ∀ [NumberField K] [IsGalois ℚ K],
      finrank ℚ K ≤ D →
      (∀ J : IntermediateField ℚ QB, J ≤ K → finrank ℚ J = 2 → J ≤ (L₀)) →
      (∀ J : IntermediateField ℚ QB, ∀ [NumberField J], J ≤ K →
        Discriminant.radical S J ∣ P ∧
        (discr J).natAbs ≤ (D.factorial * ∏ v ∈ S, v.val)^D * (Discriminant.radical S J)^D) →
      ∀ R : Gal(K/ℚ) → Prop, Stable R → PrimeError K R t e) :
    let _ := a.mode_number n B u
    let _ := a.mode_galois n B u hk
    ∀ R : Gal((F₀)/ℚ) → Prop, Stable R → PrimeError (F₀) R t e := by
  let _ := a.mode_number n B u
  let _ := a.mode_galois n B u hk
  exact h (F₀) ((a.mode_degree n B u hk).trans hD)
    (fun _ le hd => a.mode_descent n B u hk le (by
      rw [hd]
      exact Nat.not_dvd_of_pos_of_lt (by decide) odd))
    (fun _ _ le => a.mode_support n B u S hp hD hB hU hk le)

variable (hk : k ≤ n) (labels : Kummer.Labels B (p.val ^ (k+1)))
local notation "Ψ" => Kummer.labels p n (k+1) (Nat.succ_le_succ hk) B

theorem success_margin (hi : (Curve.residual E p).IsIrreducible)
    (wit : InertiaWitnesses E η) {Z : Matrix (Fin d) (Fin d) (OldRing p r q)} (hz : Zᴴ = Z)
    {d₀ : ℕ} (hd : Nat.card a.record.Q ≤ d₀)
    {C W μ e : ℝ} (hμ : 0 < μ) (he : 0 ≤ e)
    (budget : (2*(d₀:ℝ)+1)*((p.val:ℝ)^(k+1))^B.card*e ≤ μ)
    (den : |C - μ*portionOf (a.condition Ψ labels)| ≤ e)
    (num : |W - μ*portionOf (a.success Ψ labels Z)| ≤ e) :
    0 < W ∧ C ≤ 2*(d₀:ℝ)*W := by
  let _ : Finite a.record.Q := a.ready.1
  have hd₀ : 1 ≤ (d₀:ℝ) := by
    exact_mod_cast Nat.le_trans (Nat.card_pos (α := a.record.Q)) hd
  have hn := p.property.pos
  obtain ⟨h₁,h₂⟩ := a.labels_bound (Nat.succ_le_succ hk) B labels hi wit hz hd
  exact margin hμ he hd₀ (by positivity) budget h₁ h₂ den num

#print axioms mode_errors
#print axioms success_margin

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
