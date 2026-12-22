import Bridge.CommonHistoryWindowCost

/-!
# Accounting for unrejected repeated primes in the trial denominator
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 980000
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



open FrobeniusAverage in
theorem reinsert_generic {G A : Type*} [Group G] [Group A]
    (x y : ℝ) (p : Nat.Primes) (n : ℕ) (H : Subgroup G) (f : Nat.Primes → G)
    (rep : (ZMod (p.val ^ (n+1)))ˣ → G) (ψ : H →* A)
    (P : A → Prop) (base avoid : Finset Nat.Primes) (hs : base ⊆ avoid) :
    (marks (window x y avoid) f H rep ψ P).card ≤ (marks (window x y base) f H rep ψ P).card ∧
    (marks (window x y base) f H rep ψ P).card ≤ (marks (window x y avoid) f H rep ψ P).card +
      Nat.totient (p.val ^ (n+1)) * avoid.card := by
  let extra := avoid ×ˢ (Finset.univ : Finset (ZMod (p.val ^ (n+1)))ˣ)
  have lo : marks (window x y avoid) f H rep ψ P ⊆ marks (window x y base) f H rep ψ P := by
    rintro ⟨v,u⟩ h
    rw [mem_marks,window,Finset.mem_sdiff] at h ⊢
    exact ⟨⟨h.1.1,mt (@hs v) h.1.2⟩,h.2⟩
  have hi : marks (window x y base) f H rep ψ P ⊆ marks (window x y avoid) f H rep ψ P ∪ extra := by
    rintro ⟨v,u⟩ h
    by_cases hv : v ∈ avoid
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hv,Finset.mem_univ _⟩)
    apply Finset.mem_union_left
    rw [mem_marks,window,Finset.mem_sdiff] at h ⊢
    exact ⟨⟨h.1.1,hv⟩,h.2⟩
  refine ⟨Finset.card_le_card lo,(Finset.card_le_card hi).trans
    ((Finset.card_union_le _ _).trans ?_)⟩
  rw [show extra.card = _ from Finset.card_product _ _,Finset.card_univ,
    ZMod.card_units_eq_totient,mul_comm avoid.card]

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

variable (base : Finset Nat.Primes) (hs : base ⊆ avoid)

def grossError (p : Nat.Primes) (n : ℕ) (avoid : Finset Nat.Primes)
    (e₁ e₂ : ℝ) : ℝ :=
  windowError p n avoid e₁ e₂ + Nat.totient (p.val ^ (n+1)) * (avoid.card:ℝ)

include hs in
theorem reinsert (x y : ℝ) :
    (a.trials n B hk z rep avoid x y).card ≤ (a.trials n B hk z rep base x y).card ∧
    (a.trials n B hk z rep base x y).card ≤ (a.trials n B hk z rep avoid x y).card +
      Nat.totient (p.val ^ (n+1)) * avoid.card := by
  exact reinsert_generic x y p n (BaseGal p n) Frob rep (V₀).rangeRestrict
    (a.condition Ψ z) base avoid hs

variable (hl : a.endpoint n B x e₁) (hr : a.endpoint n B y e₂)
include sec hp hb hu hxy hl hr hs in
theorem gross_error :
    |((a.trials n B hk z rep base x y).card:ℝ) -
      (primeMass y - primeMass x)*portionOf (a.condition Ψ z)| ≤
      grossError p n avoid e₁ e₂ := by
  have h := abs_le.mp (a.trials_error n B hk z rep sec avoid hp hb hu hxy hl hr)
  obtain ⟨lo,hi⟩ := a.reinsert n B hk z rep avoid base hs x y
  have lower := Nat.cast_le (α := ℝ) |>.mpr lo
  have upper := Nat.cast_le (α := ℝ) |>.mpr hi
  push_cast at upper
  unfold grossError
  have hpos : 0 ≤ (Nat.totient (p.val ^ (n+1)):ℝ) * avoid.card := by positivity
  exact abs_le.mpr ⟨by linarith only [lower,h.1,hpos],by linarith only [upper,h.2]⟩


include sec hp hb hu hxy hl hr hs in
/-- Trials are sampled with replacement, excluding only base. All
successes counted here avoid the larger, history-dependent set. -/
theorem gross_margin (hi : (Curve.residual E p).IsIrreducible)
    (wit : InertiaWitnesses E η) {Z : Matrix (Fin d) (Fin d) R₀} (hz : Zᴴ = Z)
    {d₀ : ℕ} (hd : Nat.card a.record.Q ≤ d₀)
    (hm : 0 < primeMass y - primeMass x)
    (budget : (2*(d₀:ℝ)+1)*((p.val:ℝ)^(k+1))^B.card*grossError p n avoid e₁ e₂ ≤
      primeMass y - primeMass x) :
    0 < ((a.winning n B hk z rep avoid Z x y).card:ℝ) ∧
      ((a.trials n B hk z rep base x y).card:ℝ) ≤
        2*(d₀:ℝ)*((a.winning n B hk z rep avoid Z x y).card:ℝ) := by
  have he := a.gross_error n B hk z rep sec avoid hp hb hu hxy base hs hl hr
  exact a.success_margin n B hk z hi wit hz hd hm ((abs_nonneg _).trans he)
    budget he ((a.winning_error n B hk z rep sec avoid hp hb hu hxy hl hr Z).trans
      (le_add_of_nonneg_right (by positivity)))

#print axioms gross_margin

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
