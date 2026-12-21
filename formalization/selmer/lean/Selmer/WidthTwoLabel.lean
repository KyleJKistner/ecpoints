import Selmer.WidthTwoGraphs

/-!
# Transferring a rank test to a width-two step

A surjective additive reduction sends an independent uniform label
to a uniform scalar. The sample space before drawing this label may
be arbitrary. A bounded-test comparison for the rank alone suffices
and its error is unchanged. No independence between the old rank and
the relaxed image is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.WidthTwo
open Module Fintype
open scoped Classical

variable {ι k Ω B : Type*} [Field k] [Fintype k] [AddGroup B] [Fintype B]

/-- The label set may for instance be an additive group of prime power
order with its surjective reduction to the prime field. -/
theorem uniform_reduction (π : B →+ k) (sur : Function.Surjective π) (f : k → ℚ) :
    (∑ b : B, f (π b)) / card B = (∑ t : k, f t) / card k := by
  have shift (x : k) : (∑ b : B, f (x + π b)) = ∑ b : B, f (π b) := by
    obtain ⟨y,rfl⟩ := sur x
    simpa using Equiv.sum_comp (Equiv.addLeft y) (fun b => f (π b))
  have back (b : B) : (∑ x : k, f (x + π b)) = ∑ x : k, f x :=
    Equiv.sum_comp (Equiv.addRight (π b)) f
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr card_pos.ne') (Nat.cast_ne_zero.mpr card_pos.ne')]
  calc
    _ = ∑ _ : k, ∑ b : B, f (π b) := by simp [mul_comm]
    _ = ∑ x : k, ∑ b : B, f (x + π b) := Finset.sum_congr rfl fun x _ => (shift x).symm
    _ = ∑ _ : B, ∑ x : k, f x := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => back b
    _ = _ := by simp [mul_comm]

/-- Conditional expectation given only the rank. -/
def rankTest (k : Type*) [Field k] [Fintype k] (h : ℕ) (f : ℕ → ℚ) (u : ℕ) : ℚ :=
  (∑ b : k, f (nextHeight h u 0 b)) / card k

theorem average_label (π : B →+ k) (sur : Function.Surjective π) (c : k) (h u : ℕ)
    (f : ℕ → ℚ) :
    (∑ b : B, f (nextHeight h u c (π b))) / card B = rankTest k h f u := by
  rw [uniform_reduction π sur (fun b => f (nextHeight h u c b)),rankTest]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addLeft c) (fun b => f (nextHeight h u c b))]
  exact Finset.sum_congr rfl fun b _ => by simp [nextHeight,eq_comm]

theorem rankTest_bound (k : Type*) [Field k] [Fintype k] (h : ℕ)
    (f : ℕ → ℚ) (hf : ∀ d, |f d| ≤ 1) (u : ℕ) : |rankTest k h f u| ≤ 1 := by
  let g (b : k) := f (nextHeight h u 0 b)
  have pos : (0 : ℚ) < card k := Nat.cast_pos.mpr card_pos
  have key : |∑ b : k, g b| ≤ (card k : ℚ) := calc
    _ ≤ ∑ b : k, |g b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : k, (1 : ℚ) := Finset.sum_le_sum fun _ _ => hf _
    _ = _ := by simp
  apply abs_le.mpr
  change -1 ≤ (∑ b : k, g b) / card k ∧ (∑ b : k, g b) / card k ≤ 1
  rw [le_div_iff₀ pos,div_le_iff₀ pos,neg_one_mul,one_mul]
  exact abs_le.mp key

theorem uniform_rank_test (k ι : Type*) [Field k] [Fintype k] [Fintype ι] (f : ℕ → ℚ) :
    (∑ A : ι → k × k, rankTest k (card ι) f (rk A)) / card (ι → k × k) =
      P (card k) (P (card k) f) (card ι) := by
  rw [← exact_transition (fun _ : ι → k × k => (0 : k)) f]
  simp only [rankTest,div_eq_mul_inv,← Finset.sum_mul,mul_inv_rev,mul_assoc]

/-- The actual rank law on Ω can be approximate. The changes to the
heights are computed from the isotropic planes Y ω and the reduced
labels π ω b. Neither a distribution on planes conditional on the rank
nor a comparison for individual matrices is required. -/
theorem rank_test_transfer [Fintype Ω] [Fintype ι]
    (μ : Ω → ℚ) (u : Ω → ℕ) (Y : Ω → Submodule k (Local k))
    (π : Ω → (B →+ k)) (sur : ∀ ω, Function.Surjective (π ω))
    (dim : ∀ ω, finrank k (Y ω) = 2) (iso : ∀ ω, Isotropic (Y ω))
    (old : ∀ ω, finrank k (Y ω ⊓ U k : Submodule k (Local k)) = u ω)
    (le : ∀ ω, u ω ≤ card ι)
    (ε : ℚ) (compare : ∀ g : ℕ → ℚ, (∀ r, |g r| ≤ 1) →
      |(∑ ω, μ ω * g (u ω)) - (∑ A : ι → k × k, g (rk A)) / card (ι → k × k)| ≤ ε)
    (f : ℕ → ℚ) (hf : ∀ d, |f d| ≤ 1) :
    |(∑ ω, μ ω * ((∑ b : B, f (card ι - u ω +
        finrank k (Y ω ⊓ W (π ω b) : Submodule k (Local k)))) / card B))
      - P (card k) (P (card k) f) (card ι)| ≤ ε := by
  have eq (ω : Ω) :
      (∑ b : B, f (card ι - u ω + finrank k (Y ω ⊓ W (π ω b) : Submodule k (Local k)))) /
        card B = rankTest k (card ι) f (u ω) := by
    obtain ⟨c,hc⟩ := local_transition (dim ω) (iso ω) (old ω) (le ω)
    refine Eq.trans ?_ (average_label (π ω) (sur ω) c (card ι) (u ω) f)
    congr 1
    exact Finset.sum_congr rfl fun b _ => congrArg f (hc (π ω b))
  rw [Finset.sum_congr rfl (fun ω _ => congrArg (μ ω * ·) (eq ω)),
    ← uniform_rank_test k ι f]
  exact compare _ (rankTest_bound k (card ι) f hf)

end Selmer.WidthTwo

#print axioms Selmer.WidthTwo.uniform_reduction
#print axioms Selmer.WidthTwo.average_label
#print axioms Selmer.WidthTwo.rankTest_bound
#print axioms Selmer.WidthTwo.uniform_rank_test
#print axioms Selmer.WidthTwo.rank_test_transfer

