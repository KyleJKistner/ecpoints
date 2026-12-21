import Bridge.HaarFiniteFourier

/-!
# Repeated Cauchy–Schwarz for finite row differences

This is the inequality in the fair-switch argument of rank.tex. The ambient
phase group is arbitrary and finite abelian. An auxiliary finite coordinate
carries previously duplicated rows throughout the induction.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor.HaarFinite

open scoped BigOperators ComplexConjugate Classical

universe u
variable {T : Type*} [AddCommGroup T] {R : Type u} {j : ℕ}

/-- Alternate differences, taking the first copy with positive sign.
Each row is duplicated exactly once. -/
def rowDiff : ∀ j : ℕ, ((Fin j → R) → T) → (Fin j → R × R) → T
  | 0, f, _ => f Fin.elim0
  | j + 1, f, z => rowDiff j (fun y =>
      f (Fin.cons (z 0).1 y) - f (Fin.cons (z 0).2 y)) (Fin.tail z)

theorem rowDiff_cons (f : (Fin (j + 1) → R) → T) (r : R × R) (z : Fin j → R × R) :
    rowDiff (j + 1) f (Fin.cons r z) =
      rowDiff j (fun y => f (Fin.cons r.1 y) - f (Fin.cons r.2 y)) z := by
  simp only [rowDiff, Fin.cons_zero, Fin.tail_cons]

section Averages

variable {A B : Type*} [Fintype A] [Fintype B]

theorem mean_prod (f : A × B → ℂ) :
    (𝔼 x, f x) = 𝔼 a, 𝔼 b, f (a, b) := by
  rw [← Finset.expect_product Finset.univ Finset.univ f, Finset.univ_product_univ]

theorem mean_cons (f : (Fin (j + 1) → A) → ℂ) :
    (𝔼 z, f z) = 𝔼 a, 𝔼 y : Fin j → A, f (Fin.cons a y) := by
  let e := Fin.consEquiv (n := j) (fun _ => A)
  exact (Fintype.expect_equiv e (fun x => f (e x)) f (fun _ => rfl)).symm.trans
    (mean_prod (fun x => f (e x)))

private theorem sq_mean_le [Nonempty A] (g : A → ℝ) :
    (𝔼 a, g a) ^ 2 ≤ 𝔼 a, (g a) ^ 2 := by
  let m := 𝔼 a, g a
  have h : 0 ≤ 𝔼 a, (g a - m) ^ 2 :=
    Finset.expect_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    ← Finset.expect_mul, ← Finset.mul_expect, Fintype.expect_const] at h
  unfold m at h
  linarith

private theorem mean_ofReal (g : A → ℝ) :
    (𝔼 a, (g a : ℂ)) = ((𝔼 a, g a : ℝ) : ℂ) := by
  simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast]

private theorem mean_conj (g : A → ℂ) :
    (𝔼 a, conj (g a)) = conj (𝔼 a, g a) := by
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]

variable [Finite T]

/-- A single duplicated row gives the squared absolute value of its mean. -/
theorem mean_char_sub (ψ : AddChar T ℂ) (g : A → T) :
    (𝔼 z : A × A, ψ (g z.1 - g z.2)) = ((‖𝔼 a, ψ (g a)‖ ^ 2 : ℝ) : ℂ) := by
  rw [mean_prod]
  simp only [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  rw [← Fintype.expect_mul_expect, mean_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- One Cauchy–Schwarz step with all unduplicated data placed in A. -/
theorem duplicate_row [Nonempty A] (ψ : AddChar T ℂ) (f : A → B → T) :
    ‖𝔼 a, 𝔼 b, ψ (f a b)‖ ^ 2 ≤
      ‖𝔼 a, 𝔼 z : B × B, ψ (f a z.1 - f a z.2)‖ := by
  simp_rw [fun a => mean_char_sub ψ (f a)]
  rw [mean_ofReal, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  refine le_trans ?_ (sq_mean_le (fun a => ‖𝔼 b, ψ (f a b)‖))
  exact pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) _

end Averages

variable [Finite T] [Fintype R] [Nonempty R]

/-- Repeated Cauchy–Schwarz, carrying arbitrary extra data through every
duplication. In the inductive step the pair of copies of the first row
joins H and the remaining rows are then duplicated. -/
theorem repeated_cs_aux (ψ : AddChar T ℂ) (j : ℕ)
    {H : Type u} [Fintype H] [Nonempty H] (f : H → (Fin j → R) → T) :
    ‖𝔼 h, 𝔼 x, ψ (f h x)‖ ^ (2 ^ j) ≤
      ‖𝔼 h, 𝔼 z, ψ (rowDiff j (f h) z)‖ := by
  induction j generalizing H with
  | zero =>
    have h0 (h : H) (x : Fin 0 → R) : f h x = f h Fin.elim0 :=
      congrArg (f h) (Subsingleton.elim _ _)
    simp only [pow_zero, pow_one, rowDiff, h0, Fintype.expect_const, le_refl]
  | succ j ih =>
    let g (a : H × (Fin j → R)) (r : R) := f a.1 (Fin.cons r a.2)
    let F (a : H × (R × R)) (y : Fin j → R) :=
      f a.1 (Fin.cons a.2.1 y) - f a.1 (Fin.cons a.2.2 y)
    have hfirst : (𝔼 h, 𝔼 x, ψ (f h x)) = 𝔼 a, 𝔼 r, ψ (g a r) := by
      rw [mean_prod]
      refine Finset.expect_congr rfl fun h _ => ?_
      rw [mean_cons, Finset.expect_comm]
    have hmid : (𝔼 a, 𝔼 z : R × R, ψ (g a z.1 - g a z.2)) =
        𝔼 a, 𝔼 y, ψ (F a y) := by
      rw [mean_prod, mean_prod (A := H) (B := R × R)]
      exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm _ _ _
    have hlast : (𝔼 a, 𝔼 z, ψ (rowDiff j (F a) z)) =
        𝔼 h, 𝔼 z, ψ (rowDiff (j + 1) (f h) z) := by
      rw [mean_prod]
      refine Finset.expect_congr rfl fun h _ => ?_
      rw [mean_cons]
      simp only [rowDiff_cons, F]
    rw [hfirst, pow_succ', pow_mul, ← hlast]
    refine le_trans ?_ (ih F)
    rw [← hmid]
    exact pow_le_pow_left₀ (sq_nonneg _) (duplicate_row ψ g) _

/-- The fair-row inequality in the paper, for any number of rows. -/
theorem repeated_cs (ψ : AddChar T ℂ) (f : (Fin j → R) → T) :
    ‖𝔼 x, ψ (f x)‖ ^ (2 ^ j) ≤ ‖𝔼 z, ψ (rowDiff j f z)‖ := by
  simpa only [Fintype.expect_const] using
    repeated_cs_aux ψ j (fun (_ : PUnit.{u+1}) => f)

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.mean_char_sub
#print axioms ECPoints.Conductor.HaarFinite.duplicate_row
#print axioms ECPoints.Conductor.HaarFinite.repeated_cs_aux
#print axioms ECPoints.Conductor.HaarFinite.repeated_cs
