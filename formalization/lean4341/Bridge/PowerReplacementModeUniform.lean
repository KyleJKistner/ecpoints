import Bridge.PowerReplacementModeBounds

/-!
# A single absolute-prime estimate implies all pivot counts

Both kinds of field use the same degree ceiling, the same lower
field for quadratic descent and the same discriminant support budget.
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
    (odd : 3 ≤ p.val) {D P : ℕ} (hD : degreeCap E p k n ≤ D)
    (hP : ∀ q ∈ B, q.val ∣ P) {t err : ℝ}

include covers odd hD hP hk in
theorem uniform_counts
    (h : ∀ K : IntermediateField ℚ QB, ∀ [NumberField K] [IsGalois ℚ K],
      finrank ℚ K ≤ D →
      (∀ J : IntermediateField ℚ QB, J ≤ K → finrank ℚ J = 2 → J ≤ (L₀)) →
      (∀ J : IntermediateField ℚ QB, ∀ [NumberField J], J ≤ K →
        Discriminant.radical S J ∣ P ∧
        (discr J).natAbs ≤ (D.factorial * ∏ q ∈ S, q.val)^D * (Discriminant.radical S J)^D) →
      ∀ R : Gal(K/ℚ) → Prop, Stable R → PrimeError K R t err) :
    ProgressError p n t err ∧ ∀ v : Nat.Primes → ℕ, ModeError E p k n B hk v t err := by
  have field (v : Nat.Primes → ℕ) (K : IntermediateField ℚ QB)
      [NumberField K] [IsGalois ℚ K] (le : K ≤ Mode.field p (k+1) B v (L₀)) :
      ∀ R : Gal(K/ℚ) → Prop, Stable R → PrimeError K R t err :=
    h K ((subfield_bound E p k n B hk v le).trans hD)
      (fun _ hj => absolute_quadratic E p k n B hk v odd (hj.trans le))
      (fun _ _ hj => mode_support E p k n B hk v S covers hP hD (hj.trans le))
  constructor
  · let _ := progress_number p n
    let _ := (cut_galois _ (level_lc p n)).2
    exact field 0 _ (progression_le E p k n B 0) _ (progress_stable p n)
  · intro v
    let _ := mode_number E p k n B v
    let _ := mode_galois E p k n B hk v
    let _ : Normal ℚ (Mode.field p (k+1) B v (L₀)) := (mode_galois E p k n B hk v).2
    exact field v _ le_rfl _ (event_stable E p k n B hk v)

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.uniform_counts
