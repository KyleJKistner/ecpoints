import Bridge.ConductorConditionalLabels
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

include hp hi in
/-- Uniform over varying prime sets and all permutations of their readings. -/
theorem silent_tv {C c η K : ℝ} (hc : 0 < c) (hη : 0 < η) (hK : 0 ≤ K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (U : Finset Nat.Primes) (σ : Equiv.Perm (Reading p k U))
      (u : Reading p k U → ℝ), common E p n k U = cut (level p n) →
      (U.card : ℝ) ≤ Real.log (Real.log X) ^ 2 + C →
      (∀ v, 0 ≤ u v) →
      (∀ v, |u v - silentJointMass E p n k hk U σ v| ≤ K * losError c η X) →
      0 < ∑ v, u v ∧
      (∑ v, |u v / (∑ w, u w) - 1 / ((p.val : ℝ) ^ k) ^ U.card|) / 2 < δ := by
  have hβ := quietMass_pos E p n hp hi
  have hp' : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.property.one_le
  have ht : Tendsto (fun X => vectorBudget p.val C k X * (K * losError c η X))
      atTop (𝓝 0) := by
    simpa only [vectorBudget, losError, pow_zero, mul_one, one_mul, mul_assoc, mul_left_comm,
      mul_zero] using (fourier_denom_absorbs_exp_error (C_0 := C) zero_lt_one hp' hc hη k 0).const_mul K
  filter_upwards [ht.eventually (gt_mem_nhds hβ),
    ht.eventually (gt_mem_nhds (mul_pos hδ hβ))] with X h1 h2
  intro U σ u hfield hU hu he
  have hcard : ((Finset.univ : Finset (Reading p k U)).card : ℝ) ≤ vectorBudget p.val C k X := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, reading_card, Nat.cast_pow, Nat.cast_pow,
      ← pow_mul]
    exact support_le_vectorBudget hp' hU
  have hle := mul_le_mul_of_nonneg_right hcard (mul_nonneg hK (Real.exp_pos _).le :
    0 ≤ K * losError c η X)
  obtain ⟨hb, htv⟩ := width_tv_bound Finset.univ u _ (fun v _ => hu v) rfl
    (silentJointMass_sum E p n k hk U hp hi hfield σ) (fun v _ => he v) (hle.trans_lt h1) hβ
  have hid (v : Reading p k U) : silentJointMass E p n k hk U σ v / quietMass E p n =
      1 / ((p.val : ℝ) ^ k) ^ U.card := by
    rw [silentJointMass_eq E p n k hk U hp hi hfield σ v, reading_card, Nat.cast_pow,
      Nat.cast_pow, div_right_comm, div_self hβ.ne']
  simp only [hid] at htv
  exact ⟨hb, htv.trans_lt ((div_lt_iff₀ hβ).mpr (hle.trans_lt h2))⟩

end ECPoints.Curve.Sampling
#print axioms ECPoints.Curve.Sampling.silent_tv
