import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic

/-!
# Removing the proper-face tests

The finite Cauchy–Schwarz inequality used in the conditional-uniformity
argument. A state contains two independent options (false, true) in
each direction, with counting probability. Work at fixed common data.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Box

open Finset
open scoped BigOperators

variable {ι α : Type} [DecidableEq ι]

abbrev State (ι α : Type) := (ι × Bool) → α

/-- Invariance under replacing one specified option. -/
def Skips (f : State ι α → ℝ) (j : ι × Bool) : Prop :=
  ∀ x a, f (Function.update x j a) = f x

def copyAt (i : ι) (x : State ι α) : State ι α :=
  Function.update x (i, false) (x (i, true))

def both (i : ι) (f : State ι α → ℝ) (x : State ι α) : ℝ :=
  f x * f (copyAt i x)

def exchange (j : ι × Bool) (v : State ι α × α) : State ι α × α :=
  (Function.update v.1 j v.2, v.1 j)

theorem exchange_inv (j : ι × Bool) : Function.Involutive (exchange (α := α) j) := by
  rintro ⟨x,a⟩
  simp [exchange]

variable [Fintype ι] [Fintype α] [Nonempty α]

def along (j : ι × Bool) (f : State ι α → ℝ) (x : State ι α) : ℝ :=
  𝔼 a, f (Function.update x j a)

theorem average_along (j : ι × Bool) (f : State ι α → ℝ) :
    (𝔼 x, along j f x) = 𝔼 x, f x := by
  have eq := Fintype.expect_bijective (exchange (α := α) j)
      (exchange_inv j).bijective (fun v => f (Function.update v.1 j v.2))
      (fun v => f v.1) (by intro v; rfl)
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_product] at eq
  simpa only [along, Fintype.expect_const] using eq

omit [Fintype ι] [Nonempty α] in
theorem along_skips (j : ι × Bool) (f : State ι α → ℝ) : Skips (along j f) j := by
  intro x a
  simp only [along, Function.update_idem]

theorem pull (j : ι × Bool) (f g : State ι α → ℝ) (hg : Skips g j) :
    (𝔼 x, f x * g x) = 𝔼 x, along j f x * g x := by
  rw [← average_along j (fun x => f x * g x)]
  simp only [along, hg _, Finset.expect_mul]

theorem square_along (i : ι) (f : State ι α → ℝ) (hf : Skips f (i, true)) :
    (𝔼 x, (along (i, false) f x)^2) = 𝔼 x, both i f x := by
  simp only [sq]
  rw [← pull (i, false) f _ (along_skips _ _)]
  have h (x : State ι α) :
      along (i, true) (fun v => f (copyAt i v)) x = along (i, false) f x := by
    unfold along
    apply Finset.expect_congr rfl
    intro a _
    simp only [copyAt, Function.update_self]
    rw [Function.update_comm (by simp : (i, true) ≠ (i, false)), hf _]
  have e := pull (i, true) (fun v => f (copyAt i v)) f hf
  simpa only [h, both, mul_comm] using e.symm

theorem step (i : ι) (f g : State ι α → ℝ) (hf : Skips f (i, true))
    (hg : Skips g (i, false)) (hg' : ∀ x, |g x| ≤ 1) :
    (𝔼 x, f x * g x)^2 ≤ 𝔼 x, both i f x := by
  rw [pull (i, false) f g hg, ← square_along _ _ hf]
  refine (Finset.expect_mul_sq_le_sq_mul_sq univ (along (i,false) f) g).trans ?_
  have hbound : (𝔼 x, g x ^ 2) ≤ 1 := by
    apply Finset.expect_le univ_nonempty
    intro x _
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hg' x) 2
  refine mul_le_of_le_one_right ?_ hbound
  exact Finset.expect_nonneg fun _ _ => sq_nonneg _

omit [Fintype ι] [Fintype α] [Nonempty α] in
theorem both_skips {i j : ι} {b : Bool} {f : State ι α → ℝ} (hne : i ≠ j)
    (hf : Skips f (j,b)) : Skips (both i f) (j,b) := by
  intro x a
  have hj : (i, true) ≠ (j,b) := fun e => hne (congrArg Prod.fst e)
  have hk : (j,b) ≠ (i, false) := fun e => hne (congrArg Prod.fst e.symm)
  simp only [both, copyAt, Function.update_of_ne hj,
    Function.update_comm hk, hf _]

/-- The iterated product at all corners of the indicated box. -/
def cube (f : State ι α → ℝ) : List ι → State ι α → ℝ
  | [] => f
  | i :: l => cube (both i f) l

/-- Each factor in the mask omits one displayed option. None of the
functions sees the independent copies at the outset. -/
theorem remove_masks (l : List ι) (hl : l.Nodup)
    (f : State ι α → ℝ) (w : ι → State ι α → ℝ)
    (hf : ∀ i ∈ l, Skips f (i,true))
    (hw : ∀ i ∈ l, ∀ j ∈ l, Skips (w i) (j,true))
    (ho : ∀ i ∈ l, Skips (w i) (i,false))
    (hb : ∀ i ∈ l, ∀ x, |w i x| ≤ 1) :
    (𝔼 x, f x * ∏ i ∈ l.toFinset, w i x) ^ (2 ^ l.length) ≤
      𝔼 x, cube f l x := by
  induction l generalizing f w with
  | nil => simp [cube]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    let F : State ι α → ℝ := fun x => f x * ∏ j ∈ l.toFinset, w j x
    have a : Skips F (i, true) := by
      intro x t
      unfold F
      rw [hf i (by simp) x t]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      exact hw j (by simp [List.mem_toFinset.mp hj]) i (by simp) x t
    have h1 := step i F (w i) a (ho i (by simp)) (hb i (by simp))
    have eq1 (x : State ι α) :
        f x * ∏ j ∈ (i::l).toFinset, w j x = F x * w i x := by
      simp only [List.toFinset_cons, prod_insert (by simpa using hi : i ∉ l.toFinset), F]
      ac_rfl
    have eq2 (x : State ι α) :
        both i F x = both i f x * ∏ j ∈ l.toFinset, both i (w j) x := by
      simp only [both, F, prod_mul_distrib]
      ac_rfl
    simp only [eq1, List.length_cons, cube]
    rw [Nat.pow_succ', pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) h1 _).trans ?_
    simp only [eq2]
    apply ih hl (both i f) (fun j => both i (w j))
    · intro j hj
      exact both_skips (by rintro rfl; exact hi hj) (hf j (by simp [hj]))
    · intro j hj k hk
      exact both_skips (by rintro rfl; exact hi hk) (hw j (by simp [hj]) k (by simp [hk]))
    · intro j hj
      exact both_skips (by rintro rfl; exact hi hj) (ho j (by simp [hj]))
    · intro j hj x
      have bnd := hb j (by simp [hj])
      rw [both, abs_mul]
      exact (mul_le_mul (bnd x) (bnd _) (abs_nonneg _) zero_le_one).trans (by simp)

end MRChecks.Box
#print axioms MRChecks.Box.remove_masks
