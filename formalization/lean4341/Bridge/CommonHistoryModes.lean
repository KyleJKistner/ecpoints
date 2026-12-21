import Bridge.CommonHistoryCombined
import Bridge.ProcyclicPrimeCount

/-!
# Uniform degree and ramification bounds for every Fourier mode field
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 930000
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
open NumberField
variable (B : Finset Nat.Primes) (u : Nat.Primes → ℕ)
local notation "F₀" => Mode.field p (k+1) B u (a.observedField n)

theorem mode_number : NumberField (F₀) := by
  let _ := a.observed_number n
  let _ := Mode.finite p (k+1) B u (M₀)
  exact NumberField.of_module_finite ℚ _

theorem mode_galois (hk : k ≤ n) : IsGalois ℚ (F₀) := by
  let _ := a.observed_galois n
  exact root_galois _ _ (fun _ h => a.contains_base n
    (level_roots p n (k+1) (Nat.succ_le_succ hk) _ h))
    (Mode.radical_pow p (k+1) B u) (Mode.radical_ne p (k+1) B u)

theorem mode_over_linear (hk : k ≤ n) :
    ∃ r, relativeFinrank ((a.contains_linear n).trans (Mode.le_field p (k+1) B u (M₀))) =
      p.val ^ r := by
  let _ := a.observed_number n
  exact Mode.over_joint p (k+1) B u (M₀) n (Nat.succ_le_succ hk) E
    (a.contains_linear n) (a.observed_power n)

/-- Every rational prime-to-p-degree subfield, in particular every
quadratic one, already lies in the fixed linear/cyclotomic field. -/
theorem mode_descent (hk : k ≤ n) {J : IntermediateField ℚ QB} (le : J ≤ (F₀))
    (hd : ¬p.val ∣ finrank ℚ J) : J ≤ (L₀) := by
  obtain ⟨_,_⟩ := cut_galois _ (joint_lc E p _ (level_lc p n))
  have h := over_mul (bot_le : (⊥ : IntermediateField ℚ QB) ≤ J)
  rw [IntermediateField.finrank_bot,one_mul] at h
  exact prime_to_p_subfield p (bot_le : (⊥ : IntermediateField ℚ QB) ≤ (L₀))
    _ bot_le le (a.mode_over_linear n B u hk) (by rwa [h])

def modeCap (p : Nat.Primes) (n k D : ℕ) :=
  Nat.totient (p.val ^ (n+1)) * D * p.val ^ (k+1)

theorem mode_degree (hk : k ≤ n) :
    finrank ℚ (F₀) ≤ modeCap p n k (Nat.card a.record.Q) := by
  let _ := a.observed_number n
  obtain ⟨m,hm,h⟩ := Mode.power p (k+1) B u (M₀) n (Nat.succ_le_succ hk)
    (a.contains_base n)
  rw [← over_mul (Mode.le_field p (k+1) B u (M₀)),h,← over_mul (a.contains_base n),
    level_degree,modeCap,Nat.totient_prime_pow_succ p.property]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (a.relative_le n))
    (Nat.pow_le_pow_right p.property.pos hm)

variable (S : Finset Nat.Primes) (hp : p ∈ S)
    {D P : ℕ} (hD : modeCap p n k (Nat.card a.record.Q) ≤ D)
    (hB : ∀ v ∈ B, v ∈ S ∨ v.val ∣ P)
    (hU : ∀ v ∈ priorSupport E χ ∅ U, v ∈ S ∨ v.val ∣ P)

include hD hB hU hp in
theorem mode_support (hk : k ≤ n)
    {J : IntermediateField ℚ QB} [NumberField J] (le : J ≤ (F₀)) :
    Discriminant.radical S J ∣ P ∧
    (discr J).natAbs ≤ (D.factorial * ∏ r ∈ S, r.val)^D * (Discriminant.radical S J)^D := by
  let _ := a.observed_number n
  let _ := a.mode_number n B u
  apply Discriminant.subfield S J (F₀) (inclusion le) ((a.mode_degree n B u hk).trans hD)
  intro v hv hn
  have ne : v ≠ p := fun e => hv (e.symm ▸ hp)
  exact Mode.unram p (k+1) B u (M₀) v ne (fun h => hn ((hB v h).resolve_left hv))
    (a.observed_unram n (fun h => hn ((hU v h).resolve_left hv)) ne)

#print axioms mode_degree
#print axioms mode_support
#print axioms mode_descent

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
