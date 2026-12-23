import MRChecks.Rows
import MRChecks.Prime
import MRChecks.ResidualTail

/-!
# Localization at one exposed position

G below is the finite set of eligible restrictions of Frobenius.
The functions tested need not be mutually independent. Translation
of each row separately gives the zero-row bound. We pay the sampling
discrepancy once for their union.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Localize
open Finset MRChecks.Translation MRChecks.Prime MRChecks.Fourier
open scoped BigOperators

variable {G J : Type} [Fintype G] [Nonempty G] [Fintype J]
    {p d : ℕ} [Fact p.Prime]

theorem zero (F : G → Fin d → ZMod p) (tr : ∀ x, x ∈ translations F) :
    (∑ g, if F g = 0 then 1 / (Fintype.card G : ℝ) else 0) = 1 / (p:ℝ)^d := by
  classical
  have h := Evaluation.count F tr 0
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype] at h
  have h' : (Fintype.card G : ℝ) =
      p^d * ((univ.filter (fun g => F g = 0)).card : ℝ) := by exact_mod_cast h
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]
  have hp := (Fact.out : p.Prime).pos
  rw [div_eq_div_iff (by positivity) (by positivity),one_mul,mul_comm]
  exact h'.symm

variable (F : J → G → Fin d → ZMod p)

def failures : Finset G := by
  classical
  exact univ.filter fun g => ∃ j, F j g = 0

omit [Nonempty G] in
theorem mem (g : G) : g ∈ failures F ↔ ∃ j, F j g = 0 := by
  simp [failures]

theorem rows (tr : ∀ j x, x ∈ translations (F j)) :
    (∑ _g ∈ failures F, 1 / (Fintype.card G : ℝ)) ≤ Fintype.card J / (p:ℝ)^d := by
  let q : ℝ := 1 / (Fintype.card G : ℝ)
  have pos (g : G) (j : J) (_ : j ∈ univ) : 0 ≤ if F j g = 0 then q else 0 := by
    unfold q
    split <;> positivity
  have bound (g : G) (h : g ∈ failures F) :
      q ≤ ∑ j, if F j g = 0 then q else 0 := by
    obtain ⟨j,hj⟩ := (mem F g).mp h
    simpa only [hj,↓reduceIte] using single_le_sum (pos g) (mem_univ j)
  apply (sum_le_sum bound).trans
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun g _ _ => sum_nonneg (pos g))).trans
  rw [sum_comm]
  unfold q
  simp_rw [fun j => zero (F j) (tr j)]
  simp [div_eq_mul_inv]

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n]
    {A a c t : ℝ} (e : Counts G I n A a c t)

theorem actual (tr : ∀ j x, x ∈ translations (F j))
    (small : bill A a c t < 1) :
    (∑ g ∈ failures F, law e.empirical e.r g) ≤
      Fintype.card J / (p:ℝ)^d + bill A a c t := by
  apply le_trans _ (add_le_add (rows F tr) (joint e small))
  rw [← sub_le_iff_le_add',← sum_sub_distrib]
  apply (le_abs_self _).trans
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ => abs_nonneg _

variable {Ω : Type} [DecidableEq Ω] [DecidableEq G]

omit [Nonempty G] in
/-- The finite history cell can carry nonuniform weights. Conditional
Frobenius frequencies are specified by the empirical counts. -/
theorem preimage (s : Finset Ω) (w : Ω → ℝ) (f : Ω → G)
    (count : ∀ g, (∑ x ∈ s, if f x = g then w x else 0) =
      law e.empirical e.r g * ∑ x ∈ s, w x)
    (bad : Finset G) :
    (∑ x ∈ s, if x ∈ s.filter (fun x => f x ∈ bad) then w x else 0) =
    (∑ g ∈ bad, law e.empirical e.r g) * ∑ x ∈ s, w x := by
  rw [sum_mul]
  simp_rw [← count]
  rw [sum_comm (s := bad)]
  apply sum_congr rfl
  intro x hx
  simp [hx]

open MRChecks.Quotas MRChecks.Histories
variable {H : Type}

/-- For the primal space include a test for every nonzero functional.
At split positions include the dual test as well. The old unramified quotient and singular image are supplied with
linear maps and the two scalar tests. -/
structure Certificate (P : Bounds) (T : Process Ω H) (U : H) (i : ℕ)
    (s : Finset Ω) (r z : ℝ) where
  G : Type
  [fg : Fintype G]
  [ng : Nonempty G]
  [dg : DecidableEq G]
  J : Type
  [fj : Fintype J]
  I : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  p : ℕ
  [prime : Fact p.Prime]
  d : ℕ
  n : ℕ
  [nz : NeZero n]
  A : ℝ
  a : ℝ
  c : ℝ
  t : ℝ
  e : Counts G I n A a c t
  f : Ω → G
  F : J → G → Fin d → ZMod p
  count : ∀ g, (∑ x ∈ s, if f x = g then T.weight x else 0) =
    law e.empirical e.r g * ∑ x ∈ s, T.weight x
  rows : Rows.Restrictions F
  small : bill A a c t < 1
  enough : Fintype.card J / (p:ℝ)^d + bill A a c t ≤ tolerance P
  change : ∀ y ∈ s, Nonempty (Rows.Change (fun j => F j (f y)) r z (T.rank U (i+1) y))

attribute [instance] Certificate.fg Certificate.ng Certificate.dg Certificate.fj
  Certificate.fi Certificate.di Certificate.prime Certificate.nz

omit [DecidableEq G] in
theorem step (P : Bounds) (T : Process Ω H) (U : H) (i : ℕ) (s : Finset Ω)
    (r z running : ℝ) (pw : ∀ x, 0 ≤ T.weight x)
    (seen : ∀ x ∈ s, T.live i x = true ∧ T.rank U i x = r)
    (inc : ∀ x ∈ s, T.rank U (i+1) x ≤ r + P.D)
    (dual : ∀ x ∈ s, r - T.dual U i x ≤ running + P.D)
    (tested : ∀ x ∈ s, large P T U i x → Nonempty (Certificate P T U i s r z)) :
    History P T U i running z s := by
  refine History.active r seen inc dual ?_
  intro x hx h
  obtain ⟨b⟩ := tested x hx h
  refine ⟨s.filter (fun x => b.f x ∈ failures b.F),?_,?_⟩
  · rw [preimage b.e _ _ _ b.count _]
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun y _ => pw y)
    exact (actual b.F b.e (Rows.all b.rows) b.small).trans b.enough
  · intro y hy good
    exact Rows.growth (b.change y hy).some fun j hj => good
      (mem_filter.mpr ⟨hy,(mem b.F _).mpr ⟨j,hj⟩⟩)

end MRChecks.Localize
#print axioms MRChecks.Localize.step
#print axioms MRChecks.Localize.actual
