import Bridge.HaarFiniteCentralCount
import Bridge.ConductorCuts

/-!
# Uniform bound for the deterministic mass of any central family

An upper bound for the sum of reciprocals suffices for concentration
around the deterministic expected count.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite.Tame
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open Filter Topology Asymptotics
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G]
  {S : PrimeSet} {I : ℝ → PrimeSet} {A : ℝ → Nat.Primes → Finset G}

theorem Central.le_cutoff {X : ℝ} {q : Nat.Primes} (h : Central X q)
    (hx : 1 ≤ X) (ht : 1 ≤ scale X) : (q.val : ℝ) ≤ X :=
  h.2.trans (Real.rpow_le_self_of_one_le hx
    (by simpa only [div_one,scale] using one_div_le_one_div_of_le zero_lt_one ht))

theorem reciprocal_subset_le (J : PrimeSet) {X : ℝ}
    (hj : ∀ q ∈ J, (q.val : ℝ) ≤ X) :
    ∑ q ∈ J, 1 / (q.val : ℝ) ≤
      ∑ r ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, 1 / (r : ℝ) := by
  let inc : Nat.Primes ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  have hsub : J.map inc ⊆ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨q.property.pos,Nat.le_floor (hj _ hq)⟩,q.property⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r : ℕ => 1 / (r : ℝ))
    hsub (fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
  rw [Finset.sum_map] at h
  exact h

theorem CentralFamily.expected_bound (C : CentralFamily S I A) :
    expectedCount I A =O[atTop] scale := by
  obtain ⟨c,_,hc⟩ := sum_prime_inv_le_const_mul_log_log
  refine isBigO_iff.mpr ⟨(Fintype.card G : ℝ) * c, ?_⟩
  filter_upwards [eventually_ge_atTop 1, scale_top.eventually (eventually_ge_atTop 1),
    C.window, hc] with X hx ht hw h
  have hn : 0 ≤ expectedCount I A X :=
    ApproxCounts.mass_nonneg _ _ (fun q _ => mass_nonneg q _)
  rw [Real.norm_eq_abs,abs_of_nonneg hn,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans ht),
    mul_assoc]
  calc
    expectedCount I A X ≤ (Fintype.card G : ℝ) * (∑ q ∈ I X, 1 / (q.val : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro q _
      rw [expected,labelMass,← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((reciprocal_subset_le (I X) (X := X) (fun q hq =>
        (hw q hq).le_cutoff hx ht)).trans h) (Nat.cast_nonneg _)

theorem CentralFamily.concentrates [Nontrivial G] (C : CentralFamily S I A)
    {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun X => prob (fun x : Sample G S X =>
      δ * scale X ≤ |observedCount S I A X x - expectedCount I A X|)) atTop (𝓝 0) :=
  C.concentration C.expected_bound hd

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.CentralFamily.expected_bound
#print axioms ECPoints.Conductor.HaarFinite.Tame.CentralFamily.concentrates
