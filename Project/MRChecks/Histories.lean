import MRChecks.Quotas

/-!
# Local rank tests imply the normalized moment inequality

The history partition and the localization failure bound are inputs.
The ranks can include the zero subspace. A support failure sends all
later normalized moments to zero with no renormalization.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Histories
open Finset Real MRChecks.Quotas MRChecks.Exposure
open scoped BigOperators

variable {Ω H : Type} [DecidableEq Ω] (P : Bounds) (b n : ℕ)

/-- Store the two dimensions as real numbers. In the application
they are the natural dimensions embedded in the reals. -/
structure Process (Ω H : Type) where
  weight : Ω → ℝ
  live : ℕ → Ω → Bool
  rank : H → ℕ → Ω → ℝ
  dual : H → ℕ → Ω → ℝ
  lower : H → Finset H

variable (T : Process Ω H) (U : H) (i : ℕ)

def value (U : H) (i : ℕ) (x : Ω) :=
  if T.live i x then exp (T.rank U i x - barrier P n i) else 0

def large (x : Ω) :=
  P.M ≤ T.rank U i x ∧ P.M ≤ T.dual U i x ∧
  ∀ V ∈ T.lower U, P.M + T.rank V i x ≤ T.rank U i x

/-- In the arithmetic application running is the score outside plus
the score of the exposed prefix, and z is the next score minus the
indicator of the split type. -/
inductive History (running z : ℝ) (s : Finset Ω) : Prop where
  | killed (dead : ∀ x ∈ s, T.live (i+1) x = false)
  | active (r : ℝ)
      (seen : ∀ x ∈ s, T.live i x = true ∧ T.rank U i x = r)
      (inc : ∀ x ∈ s, T.rank U (i+1) x ≤ r + P.D)
      (dual : ∀ x ∈ s, r - T.dual U i x ≤ running + P.D)
      (test : ∀ x ∈ s, large P T U i x →
        ∃ fail : Finset Ω,
          (∑ y ∈ s, if y ∈ fail then T.weight y else 0) ≤
            tolerance P * ∑ y ∈ s, T.weight y ∧
          ∀ y ∈ s, y ∉ fail → T.rank U (i+1) y ≤ r + z)

omit [DecidableEq Ω] in
theorem nonneg (x : Ω) : 0 ≤ value P n T U i x := by
  unfold value
  split <;> positivity

omit [DecidableEq Ω] in
theorem rise (x : Ω) (r z : ℝ) (h : T.rank U (i+1) x ≤ r + z) :
    value P n T U (i+1) x ≤ exp (z + P.R) * exp (r - barrier P n i) := by
  unfold value
  split
  · rw [← exp_add,exp_le_exp]
    unfold barrier
    rw [Nat.cast_add,Nat.cast_one]
    linarith
  · positivity

omit [DecidableEq Ω] in
theorem other (x : Ω) (off : ¬large P T U i x) (live : T.live i x = true)
    (inc : T.rank U (i+1) x ≤ T.rank U i x + P.D) (hi : i ≤ n)
    (dual : T.rank U i x - T.dual U i x ≤ slack P b + barrier P n i + P.D) :
    value P n T U (i+1) x ≤
      exp (ceiling P b) * (1 + ∑ V ∈ T.lower U, value P n T V i x) := by
  have h := rise P n T U i x _ _ inc
  have pu := P.rpos.le
  have pd := P.dpos
  have ps : 0 ≤ slack P b := by unfold slack; positivity
  have pb : 0 ≤ barrier P n i := mul_nonneg pu (sub_nonneg.mpr (by exact_mod_cast hi))
  have pos (V) (_ : V ∈ T.lower U) : 0 ≤ value P n T V i x := nonneg P n T _ _ _
  apply h.trans
  by_cases small : T.rank U i x ≤ P.M + slack P b + barrier P n i + P.D
  · apply le_trans _ (le_mul_of_one_le_right (exp_pos _).le
      (le_add_of_nonneg_right (sum_nonneg pos)))
    rw [← exp_add,exp_le_exp]
    unfold ceiling
    linarith
  have low : ∃ V ∈ T.lower U, T.rank U i x < P.M + T.rank V i x := by
    by_contra! hn
    apply off
    exact ⟨by linarith,by linarith,hn⟩
  obtain ⟨V,hv,h₁⟩ := low
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((single_le_sum pos hv).trans (le_add_of_nonneg_left zero_le_one)) (exp_pos _).le)
  rw [value,ite_eq_left live,← exp_add,← exp_add,exp_le_exp]
  unfold ceiling
  linarith

theorem moment {running z : ℝ} {s : Finset Ω} (hi : i < n)
    (hz : |z| ≤ P.D) (prefixBound : running ≤ slack P b + barrier P n i)
    (law : History P T U i running z s) :
    (∀ x ∈ s, value P n T U (i+1) x ≤
      exp (ceiling P b) * (1 + ∑ V ∈ T.lower U, value P n T V i x)) ∨
    Nonempty (Tested s T.weight (value P n T U i) (value P n T U (i+1)) (multiplier P z)) := by
  cases law with
  | killed dead =>
    left
    intro x hx
    have ph := sum_nonneg (s := T.lower U) fun V _ => nonneg P n T V i x
    rw [value,ite_eq_right (by simp [dead x hx])]
    positivity
  | active r seen inc dual test =>
    by_cases l : ∃ x ∈ s, large P T U i x
    · obtain ⟨x,hx,h⟩ := l
      obtain ⟨fail,mass,g⟩ := test x hx h
      right
      exact ⟨⟨exp (r - barrier P n i),fun y hy => by
          rw [value,ite_eq_left (seen y hy).1,(seen y hy).2], (exp_pos _).le,
        exp (z + P.R), exp (P.D + P.R), tolerance P, fail,
        fun y hy a => rise P n T U i y r z (g y hy a),
        fun y hy => rise P n T U i y r P.D (inc y hy),
        (exp_pos _).le, (exp_pos _).le, tested P z hz, mass⟩⟩
    · left
      intro x hx
      apply other P b n T U i x (fun h => l ⟨x,hx,h⟩) (seen x hx).1 _ hi.le
      · rw [(seen x hx).2]
        exact (dual x hx).trans (add_le_add prefixBound le_rfl)
      · rw [(seen x hx).2]
        exact inc x hx

end MRChecks.Histories
#print axioms MRChecks.Histories.moment
