import MRField.Words

/-!
# Typical supports at a moving cutoff

We can choose the divisor J as large as needed after fixing the constants.
The splitting requirement is for a subset of the labels, not just for the
underlying prime. The upper bound allows a fixed enlargement T of the cutoff.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MRField.Euler
open Finset Real Filter
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {A c H X : ℝ}
open scoped Topology
variable {L : V → Type} [∀ v, Fintype (L v)]
variable {T U M : ℝ} {J i : ℕ}

def Typical (q : V → ℝ) (P : ∀ v, L v → Prop) (D : Finset V)
    (H a b : ℝ) (J i : ℕ) (x : Word L) : Prop :=
  (x.1.card : ℝ) ≤ a*i ∧
  count (below q D (edge H (i/J))) x.1 ≤ a*((i/J:ℕ):ℝ) ∧
  b*i ≤ number P x

def error (A T U b : ℝ) (J i : ℕ) :=
  highCost A T U * exp (-(i:ℝ)) +
  highCost A T U * exp (-((i/J:ℕ):ℝ)) +
  ((A+1)*T*U) * exp (-(b*i))

theorem quotient_grows (hj : 0 < J) :
    Tendsto (fun i => i / J) atTop atTop := by
  refine tendsto_atTop.2 fun n => (eventually_ge_atTop (n*J)).mono ?_
  exact fun i hi => (Nat.le_div_iff_mul_le hj).mpr hi

theorem error_tendsto (A T U : ℝ) {b : ℝ} (hb : 0 < b) (hj : 0 < J) :
    Tendsto (error A T U b J) atTop (𝓝 0) := by
  have t : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have h := tendsto_exp_neg_atTop_nhds_zero
  have h₁ := (h.comp t).const_mul (highCost A T U)
  have h₂ := (h.comp (t.comp (quotient_grows hj))).const_mul (highCost A T U)
  have h₃ := (h.comp (t.const_mul_atTop hb)).const_mul ((A+1)*T*U)
  simpa only [mul_zero,zero_add,Function.comp_def] using! (h₁.add h₂).add h₃

omit [∀ v, Fintype (L v)] in
theorem size_mono {s t : Finset (Word L)} (h : s ⊆ t) : size s ≤ size t :=
  Nat.cast_le.mpr (card_le_card h)

omit [∀ v, Fintype (L v)] in
theorem size_union (s t : Finset (Word L)) : size (s ∪ t) ≤ size s + size t := by
  unfold size
  exact_mod_cast card_union_le s t

theorem atypical (P : ∀ v, L v → Prop) (h : ∀ v ∈ D, w v = Fintype.card (L v))
    (b : Control q w D X T A U)
    (hm : 0 ≤ M) (hw : ∀ v ∈ D, w v ≤ M)
    (hh : 2 ≤ H) (hq : ∀ v, 2 ≤ q v) (hc : 0 < c) (ha : 2*A ≤ c*H)
    (hi : 1 ≤ i) (hj : 1 ≤ i/J) (hD : ∀ v ∈ D, q v ≤ edge H (i+2))
    (hl : ∀ y, H ≤ y → y ≤ edge H i → c * y ≤ theta q (marked P) D y) :
    size ((words q L D (T*X)).filter (fun x =>
      ¬ Typical q P D H (major A H) (minor c H M) J i x)) ≤
    error A T U (minor c H M) J i * mass q w D X := by
  let F := words q L D (T*X)
  let B := below q D (edge H (i/J))
  let E := fun s => major A H * i < count D s
  let G := fun s => major A H * ((i/J:ℕ):ℝ) < count B s
  let R := fun x => number P x < minor c H M * i
  have ht : F.filter (fun x => ¬ Typical q P D H (major A H) (minor c H M) J i x) ⊆
      F.filter (fun x => E x.1) ∪ F.filter (fun x => G x.1) ∪ F.filter R := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have he : count D x.1 = x.1.card := by
      rw [count,inter_eq_left.mpr (mem_window.mp (mem_words.mp hx)).1]
    simp only [mem_union,mem_filter,hx,true_and,E,G,R,he]
    unfold Typical at hx'
    push Not at hx'
    by_cases h₁ : major A H * i < x.1.card
    · exact .inl (.inl h₁)
    by_cases h₂ : G x.1
    · exact .inl (.inr h₂)
    exact .inr (hx' (le_of_not_gt h₁) (le_of_not_gt h₂))
  have hg (v) (hv : v ∈ D) : 0 ≤ marked P v ∧ marked P v ≤ w v := by
    rw [h v hv,marked]
    exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (card_filter_le _ _ |>.trans_eq card_univ)⟩
  have hB : B ⊆ below q D (edge H (i/J + 2)) :=
    below_mono _ _ ((edge_strict (one_lt_two.trans_le hh)).monotone (by omega))
  apply (size_mono ht).trans
  apply (size_union _ _).trans
  apply (add_le_add_left (size_union _ _) _).trans
  rw [error,add_mul,add_mul,word_event q D (T*X) h E,word_event q D (T*X) h G]
  exact add_le_add (add_le_add (many b hh hq hi (fun v hv => mem_below.mpr ⟨hv,hD v hv⟩))
    (many b hh hq hj hB)) ((fewer P h _ _ _).trans
    (few b hm hw hg (one_lt_two.trans_le hh) hc ha i hl))

end MRField.Euler
#print axioms MRField.Euler.atypical
#print axioms MRField.Euler.error_tendsto
