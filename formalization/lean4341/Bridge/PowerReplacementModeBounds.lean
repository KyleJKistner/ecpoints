import Bridge.PowerReplacementModeCount

/-!
# Degree, quadratic descent and support for the absolute mode fields

The same bounds hold on every subfield, including the cyclotomic
progression field. The upper bound depends on the fixed curve and
levels, and is independent of the number and sizes of the label places.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top
open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef
open ECPoints.PowerLocal.Box ECPoints.PowerLocal.Replacement
attribute [local instance] isGalois_fixedField

open ECPoints.Curve.Record
open Module IntermediateField
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (k n : ℕ) (B : PrimeSet) (hk : k ≤ n) (u : Nat.Primes → ℕ)
local notation "χ₀" => Mode.character p (k+1) B u n (Nat.succ_le_succ hk)
local notation "L₀" => Kummer.linearField E p n
local notation "M₀" => Mode.field p (k+1) B u (Kummer.linearField E p n)
local notation "Γ₀" => LinearImage E p n
local notation "Π₀" => (modePair E p k n B hk u)

open NumberField
variable (S : PrimeSet) (covers : ∀ q, MarkedData.bad E p q → q ∈ S)

def degreeCap := finrank ℚ (L₀) * p.val ^ (k+1)

include hk in
theorem mode_power :
    ∃ i ≤ k+1, relativeFinrank (Mode.le_field p (k+1) B u (L₀)) = p.val ^ i := by
  let _ : FiniteDimensional ℚ (L₀) := (cut_galois _ (joint_lc E p _ (level_lc p n))).1
  exact Mode.power p (k+1) B u (L₀) n (Nat.succ_le_succ hk) (Kummer.linear_le E p n)

include hk in
theorem degree_le : finrank ℚ (M₀) ≤ degreeCap E p k n := by
  obtain ⟨i,hi,he⟩ := mode_power E p k n B hk u
  rw [← over_mul (Mode.le_field p (k+1) B u (L₀)),he]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p.property.pos hi)

include hk in
theorem absolute_descent {J : IntermediateField ℚ QB} (le : J ≤ (M₀))
    (hd : ¬p.val ∣ finrank ℚ J) : J ≤ (L₀) := by
  obtain ⟨i,_,he⟩ := mode_power E p k n B hk u
  obtain ⟨_,_⟩ := cut_galois _ (joint_lc E p _ (level_lc p n))
  have h := over_mul (bot_le : (⊥ : IntermediateField ℚ QB) ≤ J)
  rw [IntermediateField.finrank_bot,one_mul] at h
  exact prime_to_p_subfield p
    (bot_le : (⊥ : IntermediateField ℚ QB) ≤ (L₀))
    (Mode.le_field p (k+1) B u (L₀)) bot_le le ⟨i,he⟩ (by rwa [h])

include hk in
theorem absolute_quadratic (odd : 3 ≤ p.val) {J : IntermediateField ℚ QB}
    (le : J ≤ (M₀)) (hd : finrank ℚ J = 2) : J ≤ (L₀) :=
  absolute_descent E p k n B hk u le
    (by rw [hd]; exact Nat.not_dvd_of_pos_of_lt (by decide) odd)

include covers hk in
theorem mode_support {P D : ℕ} (hP : ∀ v ∈ B, v.val ∣ P)
    (hD : degreeCap E p k n ≤ D)
    {J : IntermediateField ℚ QB} [NumberField J] (le : J ≤ (M₀)) :
    Discriminant.radical S J ∣ P ∧
    (discr J).natAbs ≤ (D.factorial * ∏ q ∈ S, q.val)^D * (Discriminant.radical S J)^D := by
  let _ := mode_number E p k n B u
  apply Discriminant.subfield S J (M₀) (inclusion le) ((degree_le E p k n B hk u).trans hD)
  intro q hq hn
  obtain ⟨ne,hg⟩ := covers_good E p (fun h => hq (covers q h))
  exact mode_unram E p k n B u ne hg (fun h => hn (hP q h))

include covers hk in
theorem all_support {D : ℕ} (hD : degreeCap E p k n ≤ D)
    {J : IntermediateField ℚ QB} [NumberField J] (le : J ≤ (M₀)) :
    Discriminant.radical S J ∣ ∏ v ∈ B, v.val ∧
    (discr J).natAbs ≤ (D.factorial * ∏ q ∈ S, q.val)^D * (Discriminant.radical S J)^D :=
  mode_support E p k n B hk u S covers
    (fun _ h => Finset.dvd_prod_of_mem _ h) hD le

theorem progression_le : cut (level p n) ≤ (M₀) :=
  (Kummer.linear_le E p n).trans (Mode.le_field _ _ _ _ _)

include hk in
theorem subfield_bound {J : IntermediateField ℚ QB} (le : J ≤ (M₀)) :
    finrank ℚ J ≤ degreeCap E p k n := by
  let _ := mode_number E p k n B u
  exact (LinearMap.finrank_le_finrank_of_injective (f := (inclusion le).toLinearMap)
    (inclusion le).injective).trans (degree_le E p k n B hk u)

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.degree_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.absolute_quadratic
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.all_support
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.subfield_bound
