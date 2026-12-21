import Bridge.PowerExposure

/-!
# Variable initial data and discarded histories

After each initial cut the rank and activity schedule can be different.
The bound is unconditional on survival and uses the original denominator.
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.Drift
open Selmer.Drift
open scoped Classical

variable {Ω : Type*} (r : Ω → ℕ) (good : Ω → Prop)

inductive Screened : Finset Ω → Prop where
  | component {S : Finset Ω} {t : List ℚ} {h : ℕ}
      (hv : Valid t) (hs : (h:ℝ) * Real.log 2 ≤ 5/16 * (t.sum : ℝ))
      (law : Exposure r good t h S) : Screened S
  | drop {S : Finset Ω} (out : ∀ x ∈ S, ¬ good x) : Screened S
  | split {u d : Finset Ω} (dis : Disjoint u d) (a : Screened u) (b : Screened d) :
      Screened (u.disjUnion d dis)

variable {r good} {S : Finset Ω}

theorem Screened.of_budget {t : List ℚ} {h : ℕ}
    (hv : Valid t) (hs : 96 * (h:ℚ) ≤ 43 * t.sum)
    (law : Exposure r good t h S) : Screened r good S := by
  have h' : 96 * (h : ℝ) ≤ 43 * (t.sum : ℝ) := by exact_mod_cast hs
  refine .component hv ?_ law
  have h₀ := Nat.cast_nonneg (α := ℝ) h
  linarith only [h', h₀, mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h₀]

theorem Screened.tail (a : Screened r good S) (n : ℕ) :
    rate S (high r good n) * 2^n ≤ 69/5 := by
  induction a with
  | component hv hs law => exact tail_budget (law.tail n) hv hs
  | drop out =>
    have law : Exposure r good [] 0 _ := .drop out
    exact varying_tail (law.tail n) (by simp [Valid]) (by norm_num)
  | @split u d dis _ _ iu id =>
    rw [rate_union u d dis]
    have b := share_bounds u d
    exact (mix_le b.1 b.2 iu id).trans (by apply le_of_eq; ring)

theorem rate_cover (s : Finset Ω) (P Q W : Ω → Prop) (cover : ∀ x, P x → Q x ∨ W x) :
    rate s P ≤ rate s Q + rate s W := by
  have sub : s.filter P ⊆ s.filter Q ∪ s.filter W := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
    rcases cover x h₂ with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h₁,h⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h₁,h⟩)
  unfold rate
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (mass_nonneg s)
  unfold mass
  exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

theorem rate_cut (s : Finset Ω) (P Q : Ω → Prop) :
    rate s P ≤ rate s (fun x => Q x ∧ P x) + rate s (fun x => ¬ Q x) := by
  apply rate_cover
  intro x h
  exact or_iff_not_imp_right.mpr (fun hq => ⟨not_not.mp hq, h⟩)

theorem Screened.unconditional (a : Screened r good S) (n : ℕ) :
    rate S (fun x => n ≤ r x) ≤ 69/5 / 2^n + rate S (fun x => ¬ good x) :=
  (rate_cut _ _ good).trans (add_le_add_left ((le_div_iff₀ (by positivity : (0:ℚ) < 2^n)).mpr
    (a.tail n)) _)

end ECPoints.Drift

#print axioms ECPoints.Drift.Screened.unconditional
