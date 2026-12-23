import MRField.Release.QADualityPadic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence of compatible integral coordinates

These lemmas use the same integer representatives and the same
ℤₚ scalars that act on each primary kernel.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 280000
namespace QADuality.Scalars
open Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]

theorem nearby {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ, (p : ℝ) ^ (-(m : ℤ)) < ε := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ h1)
  exact ⟨m,by simpa [zpow_neg,inv_pow] using hm⟩

theorem limit (x : ℕ → ℤ) (h : ∀ m n, m ≤ n → (p : ℤ)^m ∣ x n - x m) :
    ∃ z : ℚ_[p], Tendsto (fun i => (x i : ℚ_[p])) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := nearby (p := p) hε
  refine ⟨m,fun n hn => ?_⟩
  rw [dist_eq_norm,← Int.cast_sub]
  exact ((Padic.norm_int_le_pow_iff_dvd _ _).mpr (h m n hn)).trans_lt hm

theorem limit_pi {J : Type} (x : ℕ → J → ℤ)
    (h : ∀ m n, m ≤ n → ∀ j, (p : ℤ)^m ∣ x n j - x m j) :
    ∃ z : J → ℚ_[p], Tendsto (fun i j => (x i j : ℚ_[p])) atTop (𝓝 z) := by
  choose z hz using fun j => limit (p := p) (fun n => x n j) (fun m n le => h m n le j)
  exact ⟨z,tendsto_pi_nhds.mpr hz⟩

theorem approx (z : ℤ_[p]) {m n : ℕ} (le : m ≤ n) :
    ‖(repr z n : ℚ_[p]) - (z : ℚ_[p])‖ ≤ (p : ℝ)^(-(m : ℤ)) := by
  have e : (repr z n : ℤ_[p]) - z ∈ RingHom.ker (PadicInt.toZModPow n) := by
    rw [RingHom.mem_ker,map_sub,map_natCast,read,sub_self]
  rw [PadicInt.ker_toZModPow] at e
  have h : (repr z n : ℤ_[p]) - z ∈ Ideal.span {(p : ℤ_[p]) ^ m} :=
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ le) e
  simpa [PadicInt.norm_def] using (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr h

theorem limit_repr (z : ℤ_[p]) :
    Tendsto (fun n => (repr z n : ℚ_[p])) atTop (𝓝 (z : ℚ_[p])) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := nearby (p := p) hε
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [dist_eq_norm]
  exact (approx z hn).trans_lt hm

end QADuality.Scalars
#print axioms QADuality.Scalars.limit_pi
#print axioms QADuality.Scalars.limit_repr
