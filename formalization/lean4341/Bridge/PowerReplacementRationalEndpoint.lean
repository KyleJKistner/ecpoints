import Bridge.PowerReplacementRationalMinimal

/-!
# The three-field criterion at the actual prime-mode endpoint

Only one additional cyclotomic prime-ideal count is needed for the
ordinary progression, shared over all modes.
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

open ECPoints.Exclusion.PrimeIdeals ECPoints.Curve.Record
open Module NumberField IntermediateField

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (k n : ℕ) (B : PrimeSet) (hk : k ≤ n)
    (S : PrimeSet) (covers : ∀ q, MarkedData.bad E p q → q ∈ S)
    {P : ℕ} (hP : ∀ q ∈ B, q.val ∣ P)
    {X t ε : ℝ} (hp : 0 < P) (hx : (P : ℝ) ≤ X) (ht : 0 ≤ t)

local notation "F₀" => cut (ECPoints.Curve.Record.level p n)
local notation "B₀" => Real.sqrt t + S.card + Real.log X / Real.log 2

def ShortIdeals (t ε : ℝ) : Prop :=
  (let _ := progress_number p n
   IdealError (F₀) t ε) ∧
  ∀ u : Nat.Primes → ℕ, ThreeIdeals E p k n B hk u t ε

include covers hk hP hp hx ht

theorem short_counts (h : ShortIdeals E p k n B hk t ε) :
    let err := 2 * ((p.val : ℝ)+1) * (ε + (B₀))
    ProgressError p n t err ∧ ∀ u : Nat.Primes → ℕ, ModeError E p k n B hk u t err := by
  constructor
  · let _ := progress_number p n
    let _ := (cut_galois _ (level_lc p n)).2
    have hs := (mode_support E p k n B hk 0 S covers hP le_rfl
      (progression_le E p k n B 0)).1
    have he := ECPoints.Exclusion.Sparse.ideal_to_identity (F₀) S hp hx hs ht h.1
    have nn := (abs_nonneg _).trans he
    exact he.trans (le_mul_of_one_le_left nn (by linarith [Nat.cast_nonneg (α:=ℝ) p.val]))
  · intro u
    exact mode_of_three E p k n B hk u S covers hP hp hx ht (h.2 u)

theorem prime_of_three {G : Type} [CommGroup G] [Fintype G] {C : Subgroup G}
    (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1))))
    (H : InertiaType ℓ C n k)
    (pos : ∀ v ∈ B, 0 < MarkedData.width E p v)
    (away : ∀ v ∈ B, v ∉ S) (odd : 3 ≤ p.val)
    (h : ShortIdeals E p k n B hk t ε) :
    PrimeAt E p k ℓ S C B n (primeMass t)
      (cost p n * (2 * ((p.val : ℝ)+1) * (ε + (B₀)) + S.card)) t := by
  obtain ⟨h₁,h₂⟩ := short_counts E p k n B hk S covers hP hp hx ht h
  exact prime_of_galois E p k n B hk S covers pos away odd ht ℓ H h₁ h₂

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.short_counts
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.prime_of_three
