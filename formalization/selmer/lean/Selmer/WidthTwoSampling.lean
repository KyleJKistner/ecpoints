import Selmer.WidthTwoLabel
import Mathlib.Tactic.NormNum

/-!
# Rank tests on sampled localization maps

The transition estimate is conditional on a finite comparison for rank
tests. It applies to varying relaxed spaces and localization maps. The
four-column spanning estimate is for the ideal uniform model.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.WidthTwo
open Module Fintype
open scoped Classical

variable {k ι : Type*} [Field k]

/-- A simultaneous change of coordinates of the columns leaves the rank
unchanged, as needed for conjugacy-invariant sampling. -/
theorem rk_invariant (A : ι → k × k) (g : (k × k) ≃ₗ[k] (k × k)) :
    rk (g ∘ A) = rk A := by
  rw [rk,rk,Set.range_comp,← Submodule.map_span]
  exact (Submodule.equivMapOfInjective g g.injective _).finrank_eq.symm

theorem rk_two (A : ι → k × k) : rk A = 2 ↔ Submodule.span k (Set.range A) = ⊤ := by
  constructor
  · intro h
    exact Submodule.eq_top_of_finrank_eq (h.trans (plane_dim k).symm)
  · intro h
    rw [rk,h,finrank_top,plane_dim]

theorem spanning_probability (k ι : Type*) [Field k] [Fintype k] [Fintype ι] :
    (card {A : ι → k × k // Submodule.span k (Set.range A) = ⊤} : ℚ) / card (ι → k × k) =
      down (card k) (card ι) := by
  have e : (fun A : ι → k × k => Submodule.span k (Set.range A) = ⊤) =
      (fun A => rk A = 2) := funext fun A => propext (rk_two A).symm
  have count : card {A : ι → k × k // Submodule.span k (Set.range A) = ⊤} =
      card {A : ι → k × k // rk A = 2} :=
    card_congr (Equiv.subtypeEquivRight fun A => Iff.of_eq (congrFun e A))
  rw [count,count_two,count_all,down]
  push_cast
  have pos : (card k : ℚ) ^ card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr card_pos.ne')
  rw [sq,← div_mul_div_comm,sub_div,sub_div,div_self pos]

theorem down_large {q : ℚ} (hq : 3 ≤ q) {h : ℕ} (hh : 4 ≤ h) :
    15 / 16 < down q h := by
  have pos : 0 < q := by linarith
  have mono : 1 ≤ q := by linarith
  have p4 : 81 ≤ q^h := by
    apply le_trans _ (pow_le_pow_right₀ mono hh)
    exact le_trans (by norm_num : (81 : ℚ) ≤ 3^4) (pow_le_pow_left₀ (by norm_num) hq 4)
  have p3 : 27 ≤ q^(h-1) := by
    apply le_trans _ (pow_le_pow_right₀ mono (show 3 ≤ h-1 by omega))
    exact le_trans (by norm_num : (27 : ℚ) ≤ 3^3) (pow_le_pow_left₀ (by norm_num) hq 3)
  have eq : q / q^h = 1 / q^(h-1) := by
    have pos1 := pow_ne_zero (h-1) pos.ne'
    conv_lhs => rw [show h = h-1+1 by omega,pow_succ]
    field_simp
    exact mul_comm _ _
  rw [down,eq]
  have a : 1 - 1 / 81 ≤ 1 - 1 / q^h :=
    sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one (by norm_num) p4) 1
  have b : 1 - 1 / 27 ≤ 1 - 1 / q^(h-1) :=
    sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one (by norm_num) p3) 1
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul a b (by norm_num) (by linarith))

theorem four_columns (k ι : Type*) [Field k] [Fintype k] [Fintype ι]
    (hq : 3 ≤ card k) (hc : 4 ≤ card ι) :
    15 / 16 < (card {A : ι → k × k // Submodule.span k (Set.range A) = ⊤} : ℚ) /
      card (ι → k × k) := by
  rw [spanning_probability k ι]
  exact down_large (by exact_mod_cast hq) hc

/-- The off-diagonal probabilities, with the down event expressed
without truncated subtraction at heights zero and one. -/
theorem up_event (q : ℚ) (hq : q ≠ 0) (h : ℕ) :
    let test (n : ℕ) : ℚ := if n = h+2 then 1 else 0
    P q (P q test) h = 1 / q ^ (2*h+1) := by
  dsimp only
  rw [P_square q hq]
  simp [up,show h-2 ≠ h+2 by omega]

theorem down_event (q : ℚ) (hq : q ≠ 0) (h : ℕ) :
    let test (n : ℕ) : ℚ := if n+2 = h then 1 else 0
    P q (P q test) h = (1 - 1 / q^h) * (1 - q / q^h) := by
  dsimp only
  rw [P_square q hq]
  change _ = down q h
  by_cases small : h ≤ 1
  · simp [down_small q hq h small,show h+2+2 ≠ h by omega]
  · simp [show h+2+2 ≠ h by omega,show h-2+2 = h by omega]

section Changes
variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Fintype ι] (L : V →ₗ[k] Local k) (basis : Basis ι k ((U k).comap L))
    (dim : finrank k (LinearMap.range L) = 2) (iso : Isotropic (LinearMap.range L))

include basis dim iso in
theorem jump_parity (b : k) :
    finrank k ((W b).comap L) % 2 = card ι % 2 := by
  obtain ⟨c,hc⟩ := jump L basis dim iso
  have le : rk (columns L basis) ≤ card ι := finrank_range_le_card _
  rw [hc b,nextHeight]
  split_ifs <;> omega

include dim iso in
theorem spanning_drop
    (span : Submodule.span k (Set.range (columns L basis)) = ⊤) (b : k) :
    finrank k ((W b).comap L) + 2 = card ι := by
  obtain ⟨c,hc⟩ := jump L basis dim iso
  have le : rk (columns L basis) ≤ card ι := finrank_range_le_card _
  have eq := (rk_two _).mpr span
  rw [hc b,nextHeight,if_pos eq]
  omega

end Changes

variable {Ω B : Type*} [Fintype ι] [Fintype k] [Fintype Ω] [AddGroup B] [Fintype B]

/-- The sampled localization maps may have different domains. The
columns come from actual bases of the old spaces. On the left the
height tested is the dimension of the new inverse image. -/
theorem localization_transfer
    (μ : Ω → ℚ) (V : Ω → Type*) [∀ ω, AddCommGroup (V ω)] [∀ ω, Module k (V ω)]
    [∀ ω, FiniteDimensional k (V ω)]
    (L : ∀ ω, V ω →ₗ[k] Local k) (basis : ∀ ω, Basis ι k ((U k).comap (L ω)))
    (π : Ω → (B →+ k)) (sur : ∀ ω, Function.Surjective (π ω))
    (dim : ∀ ω, finrank k (LinearMap.range (L ω)) = 2)
    (iso : ∀ ω, Isotropic (LinearMap.range (L ω)))
    (ε : ℚ) (compare : ∀ g : ℕ → ℚ, (∀ r, |g r| ≤ 1) →
      |(∑ ω, μ ω * g (rk (columns (L ω) (basis ω)))) -
        (∑ A : ι → k × k, g (rk A)) / card (ι → k × k)| ≤ ε)
    (f : ℕ → ℚ) (hf : ∀ d, |f d| ≤ 1) :
    |(∑ ω, μ ω * ((∑ b : B, f (finrank k ((W (π ω b)).comap (L ω)))) / card B)) -
        P (card k) (P (card k) f) (card ι)| ≤ ε := by
  have eq (ω : Ω) :
      (∑ b : B, f (finrank k ((W (π ω b)).comap (L ω)))) / card B =
        rankTest k (card ι) f (rk (columns (L ω) (basis ω))) := by
    obtain ⟨c,hc⟩ := jump (L ω) (basis ω) (dim ω) (iso ω)
    refine Eq.trans ?_ (average_label (π ω) (sur ω) c (card ι)
      (rk (columns (L ω) (basis ω))) f)
    congr 1
    exact Finset.sum_congr rfl fun b _ => congrArg f (hc (π ω b))
  rw [Finset.sum_congr rfl (fun ω _ => congrArg (μ ω * ·) (eq ω)),
    ← uniform_rank_test k ι f]
  exact compare _ (rankTest_bound k (card ι) f hf)

end Selmer.WidthTwo

#print axioms Selmer.WidthTwo.rk_invariant
#print axioms Selmer.WidthTwo.rk_two
#print axioms Selmer.WidthTwo.spanning_probability
#print axioms Selmer.WidthTwo.down_large
#print axioms Selmer.WidthTwo.four_columns
#print axioms Selmer.WidthTwo.localization_transfer

#print axioms Selmer.WidthTwo.up_event
#print axioms Selmer.WidthTwo.down_event
#print axioms Selmer.WidthTwo.jump_parity
#print axioms Selmer.WidthTwo.spanning_drop
