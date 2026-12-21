import OAI.NumberTheory.RankCircuits.XL.North.Current
import OAI.NumberTheory.RankCircuits.XL.North.Tide
import Mathlib.NumberTheory.NumberField.Norm

/-!
# Discreteness and conjugates in a totally ramified Galois field

At a chosen embedding into the local algebraic closure, each conjugate
is induced by an inertia element. Consequently raising the local norm
to the field degree yields a rational norm. This also computes the
residue of the field norm without choosing a uniformizer.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace ECPoints.Discriminant
open OAI.NumberTheory.RankCircuits.XL North
open NumberField Module
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {q : Nat.Primes}

/-- A chosen place and inertia lifts for all automorphisms. -/
structure Total (K : Type) [Field K] [NumberField K] (q : Nat.Primes) where
  v : K →+* QL q
  lift : ∀ σ : Gal(K/ℚ), ∃ g ∈ inertia q, ∀ x, v (σ x) = g (v x)

namespace Total
variable (t : Total K q)

theorem norm_conj (σ : Gal(K/ℚ)) (x : K) : ‖t.v (σ x)‖ = ‖t.v x‖ := by
  obtain ⟨g,_,h⟩ := t.lift σ
  rw [h,norm_gloc]

theorem small_conj (σ : Gal(K/ℚ)) (x : K) : small q (t.v (σ x)) = small q (t.v x) := by
  obtain ⟨g,hg,h⟩ := t.lift σ
  rw [h,small_inertia q hg]

variable [IsGalois ℚ K]

theorem aut_card : Fintype.card Gal(K/ℚ) = finrank ℚ K := by
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

theorem prod_conj (x : K) :
    (Algebra.norm ℚ x : QL q) = ∏ σ : Gal(K/ℚ), t.v (σ x) := by
  rw [← map_prod, ← Algebra.norm_eq_prod_automorphisms ℚ, eq_ratCast, map_ratCast]

theorem abs_norm (x : K) : ‖(Algebra.norm ℚ x : QL q)‖ = ‖t.v x‖ ^ finrank ℚ K := by
  rw [t.prod_conj, norm_prod]
  simp only [t.norm_conj, Finset.prod_const, Finset.card_univ, aut_card]

theorem power_norm (x : K) :
    ‖((Algebra.norm ℚ x : ℚ) : ℚ_[q])‖ = ‖t.v x‖ ^ finrank ℚ K := by
  rw [← norm_ratQL q, map_ratCast, t.abs_norm]

theorem small_norm {x : K} (hx : ‖t.v x‖ ≤ 1) :
    small q (Algebra.norm ℚ x : QL q) = small q (t.v x) ^ finrank ℚ K := by
  have aux (S : Finset Gal(K/ℚ)) :
      small q (∏ σ ∈ S, t.v (σ x)) = small q (t.v x) ^ S.card := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert σ S h ih =>
      rw [Finset.prod_insert h, Finset.card_insert_of_notMem h, small_mul q,
        t.small_conj, ih, pow_succ']
      · rw [t.norm_conj]
        exact hx
      · rw [norm_prod]
        simp only [t.norm_conj, Finset.prod_const]
        exact pow_le_one₀ (norm_nonneg _) hx
  rw [t.prod_conj,aux,Finset.card_univ,aut_card]

theorem discrete (x : K) (a : ℕ) (h : ‖t.v x‖ ^ finrank ℚ K < ((q.val : ℝ)⁻¹) ^ a) :
    ‖t.v x‖ ^ finrank ℚ K ≤ ((q.val : ℝ)⁻¹) ^ (a + 1) := by
  rw [← t.power_norm] at h ⊢
  have hh := (Padic.norm_le_pow_iff_norm_lt_pow_add_one
    ((Algebra.norm ℚ x : ℚ) : ℚ_[q]) (-((a : ℤ) + 1))).mpr
  rw [show -((a : ℤ) + 1) + 1 = -(a : ℤ) by omega] at hh
  rw [inv_pow, ← zpow_natCast, Nat.cast_add, Nat.cast_one, ← zpow_neg]
  exact hh (by simpa only [inv_pow, zpow_neg, zpow_natCast] using h)

theorem one {x : K} (h : ‖t.v x‖ < 1) :
    ‖t.v x‖ ^ finrank ℚ K ≤ (q.val : ℝ)⁻¹ := by
  simpa using t.discrete x 0 (by
    rw [pow_zero]
    exact pow_lt_one₀ (norm_nonneg _) h (finrank_pos (R := ℚ) (M := K)).ne')

end Total
end ECPoints.Discriminant

#print axioms ECPoints.Discriminant.Total.one
#print axioms ECPoints.Discriminant.Total.small_norm
