import Bridge.PowerReplacementModeEvent

/-!
# A genuine conjugacy-invariant Frobenius condition

The event at an ordinary rational prime is exactly width zero, full
cyclotomic splitting and vanishing of the single mode. Its density
factor is the actual ratio of cardinalities, without a uniformity
assumption on prime counts.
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

variable [Normal ℚ (Mode.field p (k+1) B u (Kummer.linearField E p n))]
local notation "r₀" => (AlgEquiv.restrictNormalHom (M₀) (K₁ := QB) (F := ℚ))
local notation "E₀" => (modeEvent E p k n B hk u)


theorem event_stable : Stable (E₀) := by
  intro x y
  obtain ⟨a,rfl⟩ := AlgEquiv.restrictNormalHom_surjective QB x
  obtain ⟨b,rfl⟩ := AlgEquiv.restrictNormalHom_surjective QB y
  rw [← map_inv,← map_mul,← map_mul,event_absolute,event_absolute]
  refine and_congr ?_ ?_
  · change Sampling.width p ((residual E p).asGroupHom (b⁻¹ * a * b)).val = 0 ↔
      Sampling.width p ((residual E p).asGroupHom a).val = 0
    rw [map_mul,map_mul,map_inv,conj_width]
  · let _ := (cut_galois _ (level_lc p n)).2
    have hn := (InfiniteGalois.normal_iff_isGalois
      (Mode.field p (k+1) B u (cut (level p n)))).mpr
        (root_galois _ _ (level_roots p n (k+1) (Nat.succ_le_succ hk))
          (Mode.radical_pow p (k+1) B u) (Mode.radical_ne p (k+1) B u))
    constructor
    · intro h
      simpa only [mul_assoc,mul_inv_cancel,inv_mul_cancel,mul_one,one_mul,
        mul_inv_cancel_left] using hn.conj_mem _ h b
    · intro h
      simpa only [inv_inv] using hn.conj_mem _ h b⁻¹

variable [IsGalois ℚ (Mode.field p (k+1) B u (Kummer.linearField E p n))]

theorem event_main [FiniteDimensional ℚ (Mode.field p (k+1) B u (Kummer.linearField E p n))]
    (sur : Function.Surjective (Π₀)) (μ : ℝ) :
    μ * portionOf (E₀) = μ / Nat.totient (p.val ^ (n+1)) *
      quietMass E p n / modeSize p k n B hk u := by
  rw [portionOf,event_count E p k n B hk u sur,IsGalois.card_aut_eq_finrank,
    mode_degree E p k n B hk u sur,quietMass]
  simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv]
  ring

theorem event_prime {q : Nat.Primes} (hne : q ≠ p) :
    (E₀) (atPrime (M₀) q) ↔
      MarkedData.width E p q = 0 ∧ p.val ^ (n+1) ∣ q.val-1 ∧
      Mode.value p (k+1) B u (Frob q) = 1 := by
  change (E₀) ((r₀) (Frob q)) ↔ _
  rw [event_absolute]
  erw [fixing_root (cut (level p n)) (Mode.radical p (k+1) B u) (Frob q),
    cut_fixing _ (level_lc p n),MonoidHom.mem_ker,Mode.value_eq,
    div_eq_iff (Mode.radical_ne p (k+1) B u),one_mul]
  exact and_congr Iff.rfl (and_congr (level_frob p n hne) Iff.rfl)

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.event_stable
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.event_main
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.event_prime
