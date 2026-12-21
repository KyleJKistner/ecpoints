import Bridge.ConductorConditionalCount
import Bridge.ConductorConditionalFourier
import Bridge.ConductorConditionalSite
import Bridge.ConductorConditionalSilent
import Bridge.ConductorConditionalRestriction
noncomputable section
namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record Record.Kummer
open scoped Classical
open ECPoints.Conductor

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n k : ℕ) (hk : k ≤ n+1) (T : Finset Nat.Primes)
    (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
open Filter Topology

/-- The three endpoint errors before passage to geometric intervals. -/
def endpointLoss (c X t : ℝ) : ℝ :=
  t * Real.exp (-c * Real.sqrt (Real.log t)) + Real.sqrt t + Real.log X

include hk hp hi in
/-- The width-zero sampling estimate at η = 1/20. Take Ω to be all eligible
marked pairs in (H,J] of the prescribed inertia type, W the width cut and f
the actual readings, including any known shift. The positive scale allows
a common multiplicity when matching marked pairs to prime counts. -/
theorem silent_site_from_endpoints {C c K d : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1 / 2) (hK : 0 ≤ K) (hd : 0 < d)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (H J : ℝ) (U : Finset Nat.Primes)
      (Ω : Type*) [Finite Ω] (W : Ω → Prop) (f : Ω → Reading p k U)
      (s : ℝ) (M N : ℝ → ℝ) (F : Frequency (Reading p k U) → ℝ → ℂ),
      Real.exp (Real.log X ^ (1 / 20 : ℝ)) ≤ H →
      J = (1 + (Real.log X)⁻¹ ^ 2) * H →
      common E p n k U = cut (level p n) →
      (U.card : ℝ) ≤ Real.log (Real.log X) ^ 2 + C →
      0 < s → N J - N H = s * Nat.card Ω →
      (∀ ψ, F ψ J - F ψ H = (s : ℂ) * widthSum W f ψ) →
      d * (J - H) / Real.log X ≤ M J - M H →
      (∀ t ∈ ({H,J} : Finset ℝ), |N t - M t| ≤ K * endpointLoss c X t) →
      (∀ ψ, ∀ t ∈ ({H,J} : Finset ℝ),
        ‖F ψ t - (M t : ℂ) * widthMean (quietMass E p n) ψ‖ ≤ K * endpointLoss c X t) →
      Nonempty {x : Ω // W x} ∧
      (∑ v, |(Nat.card {x : {x : Ω // W x} // f x.val = v} : ℝ) / Nat.card {x : Ω // W x}
        - 1 / ((p.val : ℝ) ^ k) ^ U.card|) / 2 < δ := by
  have hη : 0 < (1 / 20 : ℝ) := by norm_num
  have hK' : 0 ≤ 3 * K := by positivity
  have hL : 0 ≤ 3 * (2 * (3 * K)) / (d / 2) := by positivity
  filter_upwards [los_endpoint_envelope hη hc hc', los_from_endpoints hη hc hK' hd,
    silent_site_tv E p n k hk hp hi (C := C) (half_pos hc) hη hL hδ] with X henv hlos hsite
  intro H J U Ω _ W f s M N F hH hJ hfield hU hs hn hf hm hN hF
  have hhp := (Real.exp_pos _).trans_le hH
  have hj : H ≤ J := by rw [hJ]; nlinarith [mul_nonneg (sq_nonneg (Real.log X)⁻¹) hhp.le]
  have hbound (t : ℝ) (ht : H ≤ t) :
      K * endpointLoss c X t ≤ 3 * K * t * losError c (1 / 20) X := by
    obtain ⟨h1,h2,h3⟩ := henv t (hH.trans ht)
    unfold endpointLoss
    have h4 := mul_le_mul_of_nonneg_left h1 (hhp.le.trans ht)
    linarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add h4 h2) h3) hK]
  apply hsite U (Equiv.refl _) Ω W f hfield hU
  intro v
  rw [silentJointMass_eq E p n k hk U hp hi hfield (Equiv.refl _) v]
  refine widthMass_fourier_bound W f _ _ (mul_nonneg hL (Real.exp_pos _).le) ?_ v
  intro ψ
  have hμ : ‖widthMean (quietMass E p n) ψ‖ ≤ 1 := by
    unfold widthMean
    split
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (quietMass_pos E p n hp hi)]
      unfold quietMass
      have hx : 0 < Nat.card (LinearImage E p n) := Nat.card_pos
      apply (div_le_one (by positivity)).mpr
      exact_mod_cast Nat.card_le_card_of_injective (Subtype.val : {u : LinearImage E p n // Quiet E p n u} → LinearImage E p n) Subtype.val_injective
    · simp
  have h := (hlos H J M N (F ψ) _ hhp hJ hμ hm
    ((hN H (by simp)).trans (hbound H le_rfl)) ((hN J (by simp)).trans (hbound J hj))
    ((hF ψ H (by simp)).trans (hbound H le_rfl)) ((hF ψ J (by simp)).trans (hbound J hj))).2
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [hf, hn, Complex.ofReal_mul, Complex.ofReal_natCast, mul_div_mul_left _ _ hs'] at h
  exact h

end ECPoints.Curve.Sampling
#print axioms ECPoints.Curve.Sampling.silent_site_from_endpoints
