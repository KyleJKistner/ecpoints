import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Divergence of prime reciprocals in an invertible residue class

Recover unweighted divergence from the pole bound in Mathlib. The
pointwise bound uses t ≤ exp t with t = (s − 1) log n on prime terms.
Prime powers of exponent greater than one have a summable majorant.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ECPoints.Progression
open ArithmeticFunction vonMangoldt Filter Topology

variable {m : ℕ} [NeZero m] (a : ZMod m)

def reciprocal (n : ℕ) : ℝ :=
  if n.Prime ∧ (n : ZMod m) = a then 1 / (n : ℝ) else 0

omit [NeZero m] in
private theorem majorant {s : ℝ} (hs : s ∈ Set.Ioc 1 2) (n : ℕ) :
    ‖(s-1) * (residueClass a n / (n : ℝ)^s)‖ ≤
    (if n.Prime then 0 else residueClass a n) / n + reciprocal a n := by
  have h := sub_pos.mpr hs.1
  have h' : s - 1 ≤ 1 := by linarith [hs.2]
  have hn := residueClass_nonneg a n
  rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc]
  rcases n.eq_zero_or_pos with rfl | hp
  · simp [reciprocal]
  have hp' : (0 : ℝ) < n := by exact_mod_cast hp
  by_cases p : n.Prime
  · by_cases e : (n : ZMod m) = a
    · simp only [p, ite_true, zero_div, zero_add, reciprocal, e, and_self]
      have he : (s-1) * residueClass a n ≤ (n : ℝ)^(s-1) := by
        rw [Real.rpow_def_of_pos hp', mul_comm]
        refine (mul_le_mul_of_nonneg_right ((residueClass_le a n).trans
          vonMangoldt_le_log) h.le).trans ?_
        exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hp' _) hp', one_mul]
      convert (mul_le_mul_of_nonneg_right he hp'.le) using 1
      rw [← Real.rpow_add_one hp'.ne', sub_add_cancel]
    · simp [p, reciprocal, residueClass, e]
  · simp only [p, ite_false, reciprocal, false_and, add_zero]
    refine div_le_div₀ hn (by simpa using mul_le_mul_of_nonneg_right h' hn) hp' ?_
    conv_lhs => rw [← Real.rpow_one n]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) hs.1.le

theorem divergence (ha : IsUnit a) : ¬Summable (reciprocal a) := by
  intro h
  have h0 : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (1 : ℝ)) (tendsto_id.sub_const (1 : ℝ)) (a := (1 : ℝ)))
  have hi : ∀ᶠ s : ℝ in 𝓝[>] 1, s ∈ Set.Ioc 1 2 := Ioc_mem_nhdsGT one_lt_two
  have ht : Tendsto (fun s : ℝ => ∑' n, (s-1) * (residueClass a n / (n : ℝ)^s))
      (𝓝[>] 1) (𝓝 (∑' _n : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_residueClass_non_primes_div a).add h) ?_ (hi.mono fun s hs => majorant a hs)
    intro n
    rcases n.eq_zero_or_pos with rfl | hp
    · simp
    have hn : (n : ℝ) ≠ 0 := by positivity
    have hpow := (Real.continuousAt_const_rpow (b := (1 : ℝ)) hn).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
    simpa using h0.mul ((tendsto_const_nhds (x := residueClass a n)).div hpow
      (by simpa using hn))
  rw [tsum_zero] at ht
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  have hu : (m.totient : ℝ)⁻¹ ≤ 0 + 0 * C := by
    apply ge_of_tendsto (ht.add (h0.mul_const C))
    filter_upwards [hi] with s hs
    rw [tsum_mul_left, ← mul_add, mul_comm]
    exact (div_le_iff₀ (sub_pos.mpr hs.1)).mp (sub_le_iff_le_add.mp (hC hs))
  have hm : 0 < (m.totient : ℝ)⁻¹ := inv_pos.mpr (mod_cast m.totient.pos_of_neZero)
  exact hm.not_ge (by simpa using hu)

theorem large (ha : IsUnit a) (S : Finset Nat.Primes) (b : ℝ) :
    ∃ T : Finset Nat.Primes, (∀ p ∈ T, p ∉ S ∧ (p.val : ZMod m) = a) ∧
      b < ∑ p ∈ T, 1 / (p.val : ℝ) := by
  classical
  by_contra! H
  let u (p : Nat.Primes) := if p ∉ S ∧ (p.val : ZMod m) = a then 1 / (p.val : ℝ) else 0
  have h : Summable u := by
    apply summable_of_sum_le (c := b)
    · intro p
      change 0 ≤ u p
      unfold u
      split <;> positivity
    · intro T
      unfold u
      rw [← Finset.sum_filter]
      exact H _ (fun p hp => (Finset.mem_filter.mp hp).2)
  have h' : Summable (fun p : Nat.Primes => reciprocal a p.val) := by
    apply h.congr_cofinite
    rw [Filter.EventuallyEq, eventually_cofinite]
    apply S.finite_toSet.subset
    intro p hp
    by_contra hS
    exact hp (by simp [u,reciprocal,p.property,show p ∉ S from hS])
  apply divergence a ha
  have hs := (summable_subtype_iff_indicator (s := {n | n.Prime}) (f := reciprocal a)).mp h'
  refine hs.congr fun n => ?_
  by_cases hp : n.Prime <;> simp [hp,reciprocal]

end ECPoints.Progression
#print axioms ECPoints.Progression.divergence
#print axioms ECPoints.Progression.large
