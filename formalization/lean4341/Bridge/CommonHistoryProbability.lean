import Bridge.CommonHistoryLaw
import Bridge.CommonHistoryModes

/-!
# Positive lower bound and exact conditional mass in the observed image
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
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


local notation "R" => OldRing p r q
local notation "T" => Subtype (· ∈ earlier r q)
local notation "ζ" => priorSigns q r η
local notation "J" => jointSubgroup E q r η
local notation "σ₀" => priorResidue q r p
open Selmer.Frobenius Selmer.Coprime
open Selmer.SwitchRing.Frame (form)

open ECPoints.Curve.Record
variable {n : ℕ} {A : Type*} [CommGroup A]
    (ψ : BaseGal p n →* A) (z : A)
local notation "W₀" => observations a ψ

open ECPoints.Curve.Sampling.Moments.Counts.Harmonic

theorem ratio_formula [Finite A] (hi : (Curve.residual E p).IsIrreducible)
    (wit : InertiaWitnesses E η) {Z : Matrix (Fin d) (Fin d) R} (hz : Zᴴ = Z) :
    portionOf (a.condition ψ z) =
      Nat.card (Herm p r q d) * portionOf (a.success ψ z Z) := by
  rw [portionOf,portionOf,a.exact_count ψ z hi wit hz,Nat.cast_mul,mul_div_assoc]

theorem possible [Finite A] (hi : (Curve.residual E p).IsIrreducible)
    (wit : InertiaWitnesses E η) {Z : Matrix (Fin d) (Fin d) R} (hz : Zᴴ = Z)
    (feasible : ∃ g : BaseGal p n, ψ g = z ∧ Curve.Silent E p g.val) :
    0 < Nat.card {u // a.success ψ z Z u} := by
  let _ : Finite a.record.Q := a.ready.1
  obtain ⟨g,hg,hs⟩ := feasible
  obtain ⟨h,ht,_,_,_,he,hm⟩ := a.candidate hi wit hs Z hz
  apply Nat.card_pos_iff.mpr
  exact ⟨⟨⟨(W₀).rangeRestrict h, (a.success_iff ψ z Z h).mpr
    ⟨⟨ht,(hm ψ).trans hg⟩,he⟩⟩⟩,inferInstance⟩

theorem lower [Finite A] (hi : (Curve.residual E p).IsIrreducible)
    (wit : InertiaWitnesses E η) {Z : Matrix (Fin d) (Fin d) R} (hz : Zᴴ = Z)
    (feasible : ∃ g : BaseGal p n, ψ g = z ∧ Curve.Silent E p g.val) :
    1 ≤ (Nat.card a.record.Q * (Nat.card A : ℝ)) * portionOf (a.success ψ z Z) ∧
      portionOf (a.condition ψ z) ≤ Nat.card a.record.Q * portionOf (a.success ψ z Z) := by
  let _ : Finite a.record.Q := a.ready.1
  have hs := a.possible ψ z hi wit hz feasible
  have ht : Nat.card (W₀).range ≤ Nat.card a.record.Q * Nat.card A := by
    rw [← Nat.card_prod]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hd : 0 < (Nat.card (W₀).range : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  constructor
  · rw [portionOf,← mul_div_assoc,le_div_iff₀ hd,one_mul]
    exact_mod_cast ht.trans (Nat.le_mul_of_pos_right _ hs)
  · rw [portionOf,portionOf,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hd.le
    exact_mod_cast (a.condition_card_le ψ z).trans (Nat.le_mul_of_pos_right _ hs)

variable {t : ℕ} (ht : t ≤ n+1) (B : Finset Nat.Primes)
    (labels : Kummer.Labels B (p.val ^ t))
local notation "Ψ" => Kummer.labels p n t ht B

/-- All label fibres are feasible by the silent coset theorem. The
constant D may be the same for all stages and all bounded dimensions. -/
theorem labels_bound (hi : (Curve.residual E p).IsIrreducible)
    (wit : InertiaWitnesses E η) {Z : Matrix (Fin d) (Fin d) R} (hz : Zᴴ = Z)
    {D : ℕ} (hd : Nat.card a.record.Q ≤ D) :
    1 ≤ (D : ℝ) * ((p.val : ℝ)^t)^B.card * portionOf (a.success Ψ labels Z) ∧
      portionOf (a.condition Ψ labels) ≤ (D : ℝ) * portionOf (a.success Ψ labels Z) := by
  obtain ⟨h₁,h₂⟩ := a.lower Ψ labels hi wit hz
    (ECPoints.PowerLocal.Replacement.silent_labels E p n odd hi t ht B labels)
  have h : (Nat.card a.record.Q : ℝ) ≤ D := Nat.cast_le.mpr hd
  have h₀ : 0 ≤ portionOf (a.success Ψ labels Z) := by unfold portionOf; positivity
  rw [Kummer.labels_card, Nat.card_eq_fintype_card (α := B), Fintype.card_coe,
    Nat.cast_pow,Nat.cast_pow] at h₁
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (by positivity)) h₀),
    h₂.trans (mul_le_mul_of_nonneg_right h h₀)⟩

#print axioms ratio_formula
#print axioms labels_bound

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
