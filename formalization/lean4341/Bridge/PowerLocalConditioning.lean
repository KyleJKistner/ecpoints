import Mathlib.Analysis.Complex.Basic

/-!
# Conditioning a uniform finite sample

The change of mean is the excluded proportion times the difference of
the excluded and retained means. All statements use the convention
that an empty average or probability is zero.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ECPoints.PowerLocal.Conditioning
open Filter Topology
open scoped BigOperators Classical

variable {A B : Type*}

/-- Uniform event probability, with the same cardinal normalization as
the marked sample. -/
def prob (P : A → Prop) : ℝ :=
  (Nat.card (Subtype P) : ℝ) / Nat.card A

theorem prob_nonneg (P : A → Prop) : 0 ≤ prob P :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem prob_equiv (e : B ≃ A) (P : A → Prop) :
    prob (fun b => P (e b)) = prob P := by
  unfold prob
  rw [Nat.card_congr (Equiv.subtypeEquivOfSubtype (p := P) e), Nat.card_congr e]

section Finite
variable [Fintype A] (Y : A → Prop)

theorem prob_eq_expect (P : A → Prop) :
    prob P = 𝔼 a, if P a then (1 : ℝ) else 0 := by
  rw [prob, Fintype.expect_eq_sum_div_card, Finset.sum_boole,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem prob_le_one (P : A → Prop) : prob P ≤ 1 := by
  rw [prob, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Fintype.card_subtype_le P)) (Nat.cast_nonneg _)

/-- The exact change in a normalized mean. No division by the cardinality
of the retained sample is canceled, so this covers empty subtypes. -/
theorem expect_sub {K : Type*} [Field K] [CharZero K] (u : A → K) :
    (𝔼 a, u a) - (𝔼 a : Subtype Y, u a.val) =
      ((Nat.card {a // ¬Y a} : K) / Nat.card A) *
        ((𝔼 a : {a // ¬Y a}, u a.val) - (𝔼 a : Subtype Y, u a.val)) := by
  cases isEmpty_or_nonempty A with
  | inl h =>
    simp [Nat.card_eq_fintype_card]
  | inr h =>
    have hcard : (Fintype.card A : K) =
        Fintype.card (Subtype Y) + (Fintype.card {a // ¬Y a} : K) := by
      rw [← Nat.cast_add, ← Fintype.card_sum]
      exact congrArg (Nat.cast : ℕ → K) (Fintype.card_congr (Equiv.sumCompl Y)).symm
    have hne : (Fintype.card A : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, div_mul_eq_mul_div, eq_div_iff hne,
      mul_comm _ (Fintype.card A : K), mul_sub, Fintype.card_mul_expect,
      ← Fintype.sum_subtype_add_sum_subtype Y u, hcard, add_mul, Fintype.card_mul_expect,
      mul_sub, Fintype.card_mul_expect]
    abel

private theorem norm_expect_le (u : A → ℂ) {C : ℝ} (hC : 0 ≤ C) (hu : ∀ a, ‖u a‖ ≤ C) :
    ‖𝔼 a, u a‖ ≤ C := by
  cases isEmpty_or_nonempty A with
  | inl h => simpa [Fintype.expect_eq_sum_div_card] using hC
  | inr h =>
    exact (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le Finset.univ_nonempty
      (fun a _ => hu a))

theorem norm_expect_sub_le (u : A → ℂ) {C : ℝ} (hC : 0 ≤ C) (hu : ∀ a, ‖u a‖ ≤ C) :
    ‖(𝔼 a, u a) - (𝔼 a : Subtype Y, u a.val)‖ ≤ 2 * C * prob (fun a => ¬Y a) := by
  rw [expect_sub Y, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast,
    mul_comm (2 * C), two_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (norm_expect_le _ hC (fun a => hu a.val))
      (norm_expect_le _ hC (fun a => hu a.val)))) (prob_nonneg _)

theorem prob_sub (P : A → Prop) :
    prob P - prob (fun a : Subtype Y => P a.val) =
      prob (fun a => ¬Y a) *
        (prob (fun a : {a // ¬Y a} => P a.val) - prob (fun a : Subtype Y => P a.val)) := by
  rw [prob_eq_expect P, prob_eq_expect (fun a : Subtype Y => P a.val),
    prob_eq_expect (fun a : {a // ¬Y a} => P a.val)]
  exact expect_sub Y (fun a => if P a then (1 : ℝ) else 0)

theorem abs_prob_sub_le (P : A → Prop) :
    |prob P - prob (fun a : Subtype Y => P a.val)| ≤ prob (fun a => ¬Y a) := by
  rw [prob_sub Y, abs_mul, abs_of_nonneg (prob_nonneg _)]
  apply mul_le_of_le_one_right (prob_nonneg _)
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (prob_nonneg _)).trans (prob_le_one _),
      (sub_le_self _ (prob_nonneg _)).trans (prob_le_one _)⟩

/-- The second statistic may be presented on any equivalent sample space. -/
theorem norm_expect_sub_equiv_le [Fintype B] (e : B ≃ Subtype Y)
    (u : A → ℂ) (v : B → ℂ) (hv : ∀ b, v b = u (e b).val)
    {C : ℝ} (hC : 0 ≤ C) (hu : ∀ a, ‖u a‖ ≤ C) :
    ‖(𝔼 a, u a) - (𝔼 b, v b)‖ ≤ 2 * C * prob (fun a => ¬Y a) := by
  rw [Fintype.expect_equiv e v (fun a => u a.val) hv]
  exact norm_expect_sub_le Y u hC hu

theorem abs_prob_sub_equiv_le (e : B ≃ Subtype Y)
    (P : A → Prop) (Q : B → Prop) (hQ : ∀ b, Q b ↔ P (e b).val) :
    |prob P - prob Q| ≤ prob (fun a => ¬Y a) := by
  have he : prob Q = prob (fun a : Subtype Y => P a.val) := by
    unfold prob
    rw [Nat.card_congr (Equiv.subtypeEquiv (p := Q) (q := fun a => P a.val) e hQ),
      Nat.card_congr e]
  rw [he]
  exact abs_prob_sub_le Y P

end Finite

section Limits
variable {I : Type*} {l : Filter I}
  {Ω : I → Type*} [∀ x, Fintype (Ω x)] {T : I → Type*}
  (Y : ∀ x, Ω x → Prop)
  (hsmall : Tendsto (fun x => prob (fun a => ¬Y x a)) l (𝓝 0))

include hsmall

/-- The index may be a real conductor bound tending to infinity.
Both sample types and both statistics may vary with it. -/
theorem tendsto_expect_sub_equiv [∀ x, Fintype (T x)] (e : ∀ x, T x ≃ Subtype (Y x))
    (u : ∀ x, Ω x → ℂ) (v : ∀ x, T x → ℂ) (hv : ∀ x b, v x b = u x (e x b).val)
    {C : ℝ} (hC : 0 ≤ C) (hu : ∀ x a, ‖u x a‖ ≤ C) :
    Tendsto (fun x => (𝔼 a, u x a) - (𝔼 b, v x b)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun x => norm_expect_sub_equiv_le (Y x) (e x) (u x) (v x) (hv x) hC (hu x))
    (by simpa only [mul_zero] using hsmall.const_mul (2 * C))

theorem tendsto_prob_sub_equiv (e : ∀ x, T x ≃ Subtype (Y x))
    (P : ∀ x, Ω x → Prop) (Q : ∀ x, T x → Prop) (hQ : ∀ x b, Q x b ↔ P x (e x b).val) :
    Tendsto (fun x => prob (P x) - prob (Q x)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun x => by
      rw [Real.norm_eq_abs]
      exact abs_prob_sub_equiv_le (Y x) (e x) (P x) (Q x) (hQ x)) hsmall

theorem tendsto_expect_sub (u : ∀ x, Ω x → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hu : ∀ x a, ‖u x a‖ ≤ C) :
    Tendsto (fun x => (𝔼 a, u x a) - (𝔼 a : Subtype (Y x), u x a.val)) l (𝓝 0) :=
  tendsto_expect_sub_equiv Y hsmall (fun x => Equiv.refl (Subtype (Y x)))
    u (fun x a => u x a.val) (fun _ _ => rfl) hC hu

theorem tendsto_prob_sub (P : ∀ x, Ω x → Prop) :
    Tendsto (fun x => prob (P x) - prob (fun a : Subtype (Y x) => P x a.val)) l (𝓝 0) :=
  tendsto_prob_sub_equiv Y hsmall (fun x => Equiv.refl (Subtype (Y x)))
    P (fun x a => P x a.val) (fun _ _ => Iff.rfl)

end Limits
end ECPoints.PowerLocal.Conditioning
