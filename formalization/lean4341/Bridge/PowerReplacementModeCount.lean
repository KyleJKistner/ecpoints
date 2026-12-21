import Bridge.PowerReplacementModePlaces
import Bridge.ProcyclicPrimeCount

/-!
# From ordinary Galois event counts to a whole Fourier family

One progression and one absolute Frobenius event per mode suffice.
Excluding the fixed set costs at most its cardinality. The label support
costs nothing because all its places have positive width.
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

variable (S : PrimeSet) (covers : ∀ q, MarkedData.bad E p q → q ∈ S)
    (pos : ∀ v ∈ B, 0 < MarkedData.width E p v)
    (away : ∀ v ∈ B, v ∉ S) (odd : 3 ≤ p.val)
    {t err : ℝ} (ht : 0 ≤ t)

local notation "F₀" => cut (level p n)

def ProgressError (t err : ℝ) : Prop :=
  let _ := progress_number p n
  let _ := (cut_galois _ (level_lc p n)).2
  PrimeError (F₀) (fun z => z = 1) t err

def ModeError (t err : ℝ) : Prop :=
  let _ := mode_number E p k n B u
  let _ := mode_galois E p k n B hk u
  let _ : Normal ℚ (M₀) := (mode_galois E p k n B hk u).2
  PrimeError (M₀) (modeEvent E p k n B hk u) t err

theorem deleted_error (I : PrimeSet) (μ : ℝ) (h : |(I.card : ℝ) - μ| ≤ err) :
    |((I \ S).card : ℝ) - μ| ≤ err + S.card := by
  have hc := congrArg (Nat.cast (R := ℝ)) (Finset.card_sdiff_add_card_inter I S)
  rw [Nat.cast_add] at hc
  rw [show ((I \ S).card : ℝ) - μ = (I.card - μ) - (I ∩ S).card from by linarith]
  refine (abs_sub _ _).trans (add_le_add h ?_)
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)

include ht in
theorem progress_error (hp : p ∈ S) (h : ProgressError p n t err) :
    |((primes p S n t).card : ℝ) - primeMass t / Nat.totient (p.val ^ (n+1))| ≤
      err + S.card := by
  let _ := progress_number p n
  let _ := (cut_galois _ (level_lc p n)).2
  have he : primes p S n t = frobeniusBelow (F₀) (fun z => z = 1) t \ S := by
    ext q
    rw [progress_places p n S hp ht,Finset.mem_sdiff,mem_frobeniusBelow _ _ q ht]
    tauto
  rw [he,← progress_main p n]
  exact deleted_error S _ _ h

include covers pos away odd ht in
theorem mode_error (h : ModeError E p k n B hk u t err) :
    |((modePrimes E p k S n B u 1 t).card : ℝ) -
      primeMass t / Nat.totient (p.val ^ (n+1)) * quietMass E p n /
      modeSize p k n B hk u| ≤ err + S.card := by
  let _ := mode_number E p k n B u
  let _ := mode_galois E p k n B hk u
  let _ : Normal ℚ (M₀) := (mode_galois E p k n B hk u).2
  have he : modePrimes E p k S n B u 1 t =
      frobeniusBelow (M₀) (modeEvent E p k n B hk u) t \ S := by
    ext q
    rw [mode_places E p k n B hk u S covers pos ht,
      Finset.mem_sdiff,mem_frobeniusBelow _ _ q ht]
    tauto
  have sur := mode_good E p k n B hk u odd fun v hv =>
    covers_good E p (fun h => away v hv (covers v h))
  rw [he,← event_main E p k n B hk u sur]
  exact deleted_error S _ _ h

include covers pos away odd ht in
theorem single_of_galois (h₁ : ProgressError p n t err)
    (h₂ : ∀ u : Nat.Primes → ℕ, ModeError E p k n B hk u t err) :
    SingleAt E p k S n B hk (primeMass t) (err + S.card) t :=
  ⟨progress_error p n S ht (covers p (.inl rfl)) h₁,
    fun u => mode_error E p k n B hk u S covers pos away odd ht (h₂ u)⟩

include covers pos away odd ht in
theorem prime_of_galois {G : Type} [CommGroup G] [Fintype G] {C : Subgroup G}
    (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1))))
    (H : InertiaType ℓ C n k) (h₁ : ProgressError p n t err)
    (h₂ : ∀ u : Nat.Primes → ℕ, ModeError E p k n B hk u t err) :
    PrimeAt E p k ℓ S C B n (primeMass t) (cost p n * (err + S.card)) t :=
  prime_at E p k ℓ S n B H hk pos odd
    (single_of_galois E p k n B hk S covers pos away odd ht h₁ h₂)

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.progress_error
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.mode_error
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.single_of_galois
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.prime_of_galois
