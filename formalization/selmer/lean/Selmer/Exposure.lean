import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Finite sampling of marked primes, with conditional copies

Fix the outside data, including the occupied intervals and the allowed
types. At position `i`, the finite type `X i` consists of admissible
marked primes. Its label `v i` records a whole evaluation vector. Different
positions may have different label spaces. Nothing requires the entries
of a label to be independent, or even all labels to be possible.

The results below are exact finite identities for rational test functions.
Empty spaces contribute zero. The input is the uniform law on the retained
product for fixed outside data. Deriving that product description from a
conductor count and estimating the Frobenius test functions are separate
arithmetic questions.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Exposure

section Uniform

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The uniform mean, with zero contribution from an empty space. -/
def uniform (f : A → ℚ) : ℚ := (∑ x, f x) / Fintype.card A

theorem uniform_empty [IsEmpty A] (f : A → ℚ) : uniform f = 0 := by
  simp [uniform, Fintype.card_eq_zero]

theorem uniform_const [Nonempty A] (c : ℚ) : uniform (fun _ : A => c) = c := by
  rw [uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem uniform_equiv (e : A ≃ B) (f : B → ℚ) :
    uniform (fun x => f (e x)) = uniform f := by
  rw [uniform, uniform, e.sum_comp, Fintype.card_congr e]

theorem uniform_prod (f : A × B → ℚ) :
    uniform f = uniform (fun x => uniform (fun y => f (x, y))) := by
  simp only [uniform, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    div_eq_mul_inv, mul_inv_rev, ← Finset.sum_mul, mul_assoc]

theorem uniform_mul (f : A → ℚ) (c : ℚ) :
    uniform (fun x => f x * c) = uniform f * c := by
  rw [uniform, uniform, ← Finset.sum_mul]
  ring

/-- Factorization for two independent draws, allowing replacement. -/
theorem independent (f : A → ℚ) (g : B → ℚ) :
    uniform (fun z : A × B => f z.1 * g z.2) = uniform f * uniform g := by
  rw [uniform_prod, ← uniform_mul]
  apply congrArg uniform
  funext x
  dsimp only
  rw [uniform, uniform, ← Finset.mul_sum, mul_div_assoc]

theorem first_copy (f : A → ℚ) :
    uniform (fun z : A × A => f z.1) = uniform f := by
  rw [uniform_prod]
  apply congrArg uniform
  funext x
  haveI : Nonempty A := ⟨x⟩
  exact uniform_const (A := A) (f x)

end Uniform

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- The uniform law on all tuples consists of independent uniform draws.
In particular the tests may be indicators of arbitrary coordinate events. -/
theorem uniform_pi (f : ∀ i, X i → ℚ) :
    uniform (fun x : ∀ i, X i => ∏ i, f i (x i)) = ∏ i, uniform (f i) := by
  simp only [uniform, Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib, Fintype.prod_sum]

/-- Choose one sample at each position. True selects the second copy. -/
def pick (s : ι → Bool) (x y : ∀ i, X i) : ∀ i, X i :=
  fun i => if s i then y i else x i

/-- Exchange the selected coordinates between the copies. -/
def exchange (s : ι → Bool) : Equiv.Perm ((∀ i, X i) × (∀ i, X i)) :=
  Function.Involutive.toPerm (fun z => (pick s z.1 z.2, pick s z.2 z.1)) (by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> cases h : s i <;> simp [pick, h])

/-- A fixed mask preserves even the joint law of the two complementary
choices. Its distribution will be allowed to depend on the labels below. -/
theorem exchange_law (s : ι → Bool) (f : (∀ i, X i) × (∀ i, X i) → ℚ) :
    uniform (fun z : (∀ i, X i) × (∀ i, X i) => f (pick s z.1 z.2, pick s z.2 z.1)) = uniform f :=
  uniform_equiv (exchange s) f

theorem pick_law (s : ι → Bool) (f : (∀ i, X i) → ℚ) :
    uniform (fun z : (∀ i, X i) × (∀ i, X i) => f (pick s z.1 z.2)) = uniform f :=
  (exchange_law s (fun z => f z.1)).trans (first_copy f)

end Product

section Conditioning

variable {ι : Type*} {X L : ι → Type*} (v : ∀ i, X i → L i)

/-- Labels of the sampled tuple, one whole vector per position. -/
def labels (x : ∀ i, X i) : ∀ i, L i := fun i => v i (x i)

/-- Allowed markings after the label at one position has been prescribed. -/
abbrev Cell (a : ∀ i, L i) (i : ι) := {x : X i // v i x = a i}

/-- The product of the conditioned sets. -/
abbrev Sample (a : ∀ i, L i) := ∀ i, Cell v a i

def forget (a : ∀ i, L i) (x : Sample v a) : ∀ i, X i := fun i => (x i).val

theorem labels_forget (a : ∀ i, L i) (x : Sample v a) : labels v (forget v a x) = a :=
  funext fun i => (x i).property

/-- Prescribing the complete list of labels is a product restriction. -/
def fibre (a : ∀ i, L i) : Sample v a ≃ {x // labels v x = a} where
  toFun x := ⟨forget v a x, labels_forget v a x⟩
  invFun x i := ⟨x.val i, congrFun x.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem feasible (a : ∀ i, L i) :
    Nonempty (Sample v a) ↔ ∀ i, ∃ x, v i x = a i := by
  constructor
  · rintro ⟨x⟩ i
    exact ⟨_, (x i).property⟩
  intro h
  exact ⟨fun i => ⟨Classical.choose (h i), Classical.choose_spec (h i)⟩⟩

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (L i)]

/-- Probability of observing the given labels before copying. -/
def mass (a : ∀ i, L i) : ℚ := Fintype.card (Sample v a) / (Fintype.card (∀ i, X i) : ℚ)

theorem mass_product (a : ∀ i, L i) :
    mass v a = ∏ i, (Fintype.card (Cell v a i) : ℚ) / Fintype.card (X i) := by
  simp only [mass, Sample, Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib]

theorem mass_empty (a : ∀ i, L i) [IsEmpty (Sample v a)] : mass v a = 0 := by
  simp [mass, Fintype.card_eq_zero]

theorem mass_pos (a : ∀ i, L i) :
    0 < mass v a ↔ ∀ i, ∃ x, v i x = a i := by
  rw [← feasible]
  constructor
  · intro h
    by_contra bad
    haveI := not_nonempty_iff.mp bad
    exact h.ne' (mass_empty v a)
  · rintro ⟨x⟩
    haveI : Nonempty (Sample v a) := ⟨x⟩
    haveI : Nonempty (∀ i, X i) := ⟨forget v a x⟩
    exact div_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)

/-- Exact restriction of the original average. This remains valid for
impossible conditioning data, including an empty original space. -/
theorem restrict (a : ∀ i, L i) (f : (∀ i, X i) → ℚ) :
    uniform (fun x => if labels v x = a then f x else 0) =
      mass v a * uniform (fun y => f (forget v a y)) := by
  have count : (∑ x, if labels v x = a then f x else 0) =
      ∑ y : Sample v a, f (forget v a y) := by
    rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun x => labels v x = a)
      (fun x => by simp)]
    exact ((fibre v a).sum_comp (fun z => f z.val)).symm
  rw [uniform, count, mass, uniform]
  cases isEmpty_or_nonempty (Sample v a) with
  | inl h => simp [Fintype.card_eq_zero]
  | inr h =>
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem mass_event (a : ∀ i, L i) :
    uniform (fun x => if labels v x = a then 1 else 0) = mass v a := by
  rw [restrict v a (fun _ => 1)]
  cases isEmpty_or_nonempty (Sample v a) with
  | inl h => rw [mass_empty v a, zero_mul]
  | inr h => rw [uniform_const, mul_one]

/-- Dividing by the actual event probability gives the product of the
uniform laws on the individual cells for every feasible label tuple. -/
theorem conditional_pi (a : ∀ i, L i) (ha : ∀ i, ∃ x, v i x = a i) (f : ∀ i, X i → ℚ) :
    uniform (fun x => if labels v x = a then ∏ i, f i (x i) else 0) /
        uniform (fun x => if labels v x = a then 1 else 0) =
      ∏ i, uniform (fun y : Cell v a i => f i y.val) := by
  rw [mass_event, restrict v a (fun x => ∏ i, f i (x i)),
    mul_div_cancel_left₀ _ ((mass_pos v a).mpr ha).ne']
  exact uniform_pi (fun i (y : Cell v a i) => f i y.val)

variable [∀ i, Fintype (L i)]

/-- Average over the observed labels to recover the original law. -/
theorem disintegrate (f : (∀ i, X i) → ℚ) :
    (∑ a, mass v a * uniform (fun y => f (forget v a y))) = uniform f := by
  simp_rw [← restrict v _ f]
  simp only [uniform, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem mass_total [Nonempty (∀ i, X i)] : ∑ a, mass v a = 1 := by
  simp_rw [← mass_event v]
  simp only [uniform, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simpa [uniform, div_eq_mul_inv] using uniform_const (A := ∀ i, X i) 1

end Conditioning

section Copies

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X L : ι → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (L i)] [∀ i, Fintype (L i)] (v : ∀ i, X i → L i)

/-- Sample the labels just once. Given them, draw an independent pair
with replacement from the product of cells. -/
def copies (F : (a : ∀ i, L i) → Sample v a × Sample v a → ℚ) : ℚ :=
  ∑ a, mass v a * uniform (F a)

/-- Complete copies are independent given their labels. Unconditionally
this is a mixture of product laws and need not be a product law. -/
theorem copies_product (f g : (∀ i, X i) → ℚ) :
    copies v (fun a z => f (forget v a z.1) * g (forget v a z.2)) =
      ∑ a, mass v a * (uniform (fun x => f (forget v a x)) *
        uniform (fun y => g (forget v a y))) := by
  apply Fintype.sum_congr
  intro a
  exact congrArg (mass v a * ·)
    (independent (fun x => f (forget v a x)) (fun y => g (forget v a y)))

/-- A fixed choice for each label tuple, made before seeing the two draws. -/
theorem switched (s : (∀ i, L i) → ι → Bool) (f : (∀ i, X i) → ℚ) :
    copies v (fun a z => f (forget v a (pick (s a) z.1 z.2))) = uniform f := by
  refine Eq.trans ?_ (disintegrate v f)
  apply Fintype.sum_congr
  intro a
  exact congrArg (mass v a * ·) (pick_law (s a) (fun x => f (forget v a x)))

theorem marginals (f : (∀ i, X i) → ℚ) :
    copies v (fun a z => f (forget v a z.1)) = uniform f ∧
    copies v (fun a z => f (forget v a z.2)) = uniform f :=
  ⟨switched v (fun _ _ => false) f, switched v (fun _ _ => true) f⟩

/-- The random mask has conditional weights `w a`, independent of the pair
once the labels are given. Its bits need not be independent of one another.
Only normalization on feasible data is used, so signed weights also work. -/
theorem random_switch (w : (∀ i, L i) → (ι → Bool) → ℚ)
    (norm : ∀ a, Nonempty (Sample v a) → ∑ s, w a s = 1) (f : (∀ i, X i) → ℚ) :
    (∑ a, mass v a * ∑ s, w a s * uniform (fun z : Sample v a × Sample v a =>
        f (forget v a (pick s z.1 z.2)))) = uniform f := by
  refine Eq.trans ?_ (disintegrate v f)
  apply Fintype.sum_congr
  intro a
  cases isEmpty_or_nonempty (Sample v a) with
  | inl h => rw [mass_empty v a, zero_mul, zero_mul]
  | inr h =>
    simp_rw [pick_law _ (fun x => f (forget v a x))]
    rw [← Finset.sum_mul, norm a h, one_mul]

/-- Independent fair switch bits. The outside average is over the
original labels, including any zero-mass labels. -/
theorem fair_switch (f : (∀ i, X i) → ℚ) :
    (∑ a, mass v a * uniform (fun s : ι → Bool =>
        uniform (fun z : Sample v a × Sample v a => f (forget v a (pick s z.1 z.2))))) =
      uniform f := by
  refine Eq.trans ?_ (disintegrate v f)
  apply Fintype.sum_congr
  intro a
  simp_rw [pick_law _ (fun x => f (forget v a x))]
  rw [uniform_const]

end Copies

section History

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*}

/-- Exchange the mark at one position with a fresh mark in its own cell. -/
def resample (i : ι) : Equiv.Perm ((∀ j, X j) × X i) :=
  Function.Involutive.toPerm (fun z => (Function.update z.1 i z.2, z.1 i)) (by
    rintro ⟨x,t⟩
    simp [Function.update_idem])

/-- Dependence only on the coordinates already revealed. -/
def Past {B : Type*} (S : Finset ι) (H : (∀ j, X j) → B) : Prop :=
  ∀ x y, (∀ j ∈ S, x j = y j) → H x = H y

variable [Fintype ι] [∀ j, Fintype (X j)] {S : Finset ι} {i : ι}

/-- The test function itself may be chosen from the past. Integrating out
the next draw can be done before the other averages. -/
theorem next_draw (hi : i ∉ S) (F : (∀ j, X j) → X i → ℚ) (past : Past S F) :
    uniform (fun x => F x (x i)) = uniform (fun x => uniform (F x)) := by
  let G : (∀ j, X j) × X i → ℚ := fun z => F z.1 z.2
  have e := uniform_equiv (resample i) G
  rw [uniform_prod, uniform_prod G] at e
  refine Eq.trans ?_ e
  apply congrArg uniform
  funext x
  haveI : Nonempty (X i) := ⟨x i⟩
  have update : ∀ t, F (Function.update x i t) = F x := by
    intro t
    apply past
    intro j hj
    exact Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
  change F x (x i) = uniform (fun t : X i => F (Function.update x i t) (x i))
  simp_rw [update, uniform_const]

/-- Reveal the entire first copy, then any subset of the second copy.
The next test may depend on everything revealed, including the baseline
mark at the very position now being sampled. -/
theorem after_baseline (hi : i ∉ S)
    (F : (∀ j, X j) × (∀ j, X j) → X i → ℚ)
    (past : ∀ b, Past S (fun x => F (b,x))) :
    uniform (fun z => F z (z.2 i)) = uniform (fun z => uniform (F z)) := by
  rw [uniform_prod, uniform_prod (fun z => uniform (F z))]
  apply congrArg uniform
  funext b
  exact next_draw hi (fun x => F (b,x)) (past b)

/-- On a history of positive mass this is the usual ratio formula.
Take `H` to be its indicator. More generally any past weight works. -/
theorem conditional_next (hi : i ∉ S) (H : (∀ j, X j) × (∀ j, X j) → ℚ)
    (past : ∀ b, Past S (fun x => H (b,x))) (positive : 0 < uniform H) (g : X i → ℚ) :
    uniform (fun z => H z * g (z.2 i)) / uniform H = uniform g := by
  rw [after_baseline hi (fun z t => H z * g t) (by
    intro b x y h
    exact congrArg (fun c t => c * g t) (past b x y h))]
  have pull : ∀ c, uniform (fun t => c * g t) = c * uniform g := by
    intro c
    rw [uniform, uniform, ← Finset.mul_sum, mul_div_assoc]
  simp_rw [pull, uniform_mul, mul_div_cancel_left₀ _ positive.ne']

end History

section LabelledHistory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X L : ι → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (L i)] [∀ i, Fintype (L i)] (v : ∀ i, X i → L i)

/-- On the original two-copy space, average the next observation over its
own prescribed cell. Label-dependent exposure orders and tests vanishing
on discarded histories are allowed. No conditioning on future survival
enters either side. -/
theorem copies_exposure (S : (∀ i, L i) → Finset ι) (i : (∀ j, L j) → ι)
    (hi : ∀ a, i a ∉ S a)
    (F : (a : ∀ j, L j) → Sample v a × Sample v a → Cell v a (i a) → ℚ)
    (past : ∀ a b, Past (S a) (fun x => F a (b,x))) :
    copies v (fun a z => F a z (z.2 (i a))) =
      copies v (fun a z => uniform (F a z)) := by
  apply Fintype.sum_congr
  intro a
  exact congrArg (mass v a * ·) (after_baseline (hi a) (F a) (past a))

end LabelledHistory

section AtomWeights

open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X L : ι → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (L i)] [∀ i, Fintype (L i)] (v : ∀ i, X i → L i)

/-- Completed outcomes, including the common labels and both copies. -/
abbrev Outcome := Σ a, Sample v a × Sample v a

/-- Atom weights for use in finite event sums. -/
def weight (z : Outcome v) : ℚ :=
  mass v z.1 / Fintype.card (Sample v z.1 × Sample v z.1)

omit [∀ i, Fintype (L i)] in
theorem weight_nonneg (z : Outcome v) : 0 ≤ weight v z :=
  div_nonneg ((mass_pos v z.1).mpr ((feasible v z.1).mp ⟨z.2.1⟩)).le (Nat.cast_nonneg _)

theorem weighted (f : Outcome v → ℚ) :
    ∑ z, weight v z * f z = copies v (fun a x => f ⟨a,x⟩) := by
  rw [Fintype.sum_sigma]
  apply Fintype.sum_congr
  intro a
  dsimp only [weight, uniform]
  rw [← Finset.mul_sum, div_mul_eq_mul_div, mul_div_assoc]

theorem weight_total :
    (∑ z, weight v z) = uniform (fun _ : ∀ i, X i => 1) := by
  simpa only [mul_one] using (weighted v (fun _ => 1)).trans
    (marginals v (fun _ => 1)).1

theorem weight_le_one : (∑ z, weight v z) ≤ 1 := by
  rw [weight_total]
  cases isEmpty_or_nonempty (∀ i, X i) with
  | inl h => rw [uniform_empty]; exact zero_le_one
  | inr h => rw [uniform_const]

theorem weighted_event (E : Outcome v → Prop) [DecidablePred E] :
    (∑ z, if E z then weight v z else 0) =
      copies v (fun a x => if E ⟨a,x⟩ then 1 else 0) := by
  simpa only [mul_ite, mul_one, mul_zero] using weighted v (fun z => if E z then 1 else 0)

/-- Transfers any one-copy event bound, including a divisor bound, to
either complete copy or to a selection specified by the common labels. -/
theorem event_switch (s : (∀ i, L i) → ι → Bool) (E : (∀ i, X i) → Prop) :
    (∑ z : Outcome v, if E (forget v z.1 (pick (s z.1) z.2.1 z.2.2))
      then weight v z else 0) = uniform (fun x => if E x then 1 else 0) := by
  rw [weighted_event]
  exact switched v s (fun x => if E x then 1 else 0)

/-- A history event fixes the labels and is measurable from the baseline
and the positions in `S` of the second copy. The whole history mass times
the cell probability is exactly the mass of the history followed by a hit.
This also covers histories of zero mass. -/
theorem history_mass {S : Finset ι} {i : ι} (hi : i ∉ S) (a : ∀ j, L j)
    (H : Outcome v → Prop) (fixed : ∀ z, H z → z.1 = a)
    (past : ∀ b, Past S (fun x => H ⟨a,b,x⟩)) (hit : X i → Prop) :
    (∑ z : Outcome v, if H z ∧ hit (z.2.2 i).val then weight v z else 0) =
      (∑ z, if H z then weight v z else 0) *
        uniform (fun t : Cell v a i => if hit t.val then 1 else 0) := by
  rw [weighted_event v (fun z => H z ∧ hit (z.2.2 i).val), weighted_event v H,
    copies, copies, Finset.sum_mul]
  apply Fintype.sum_congr
  intro c
  by_cases hc : c = a
  · subst c
    let F : Sample v a × Sample v a → Cell v a i → ℚ :=
      fun z t => if H ⟨a,z⟩ ∧ hit t.val then 1 else 0
    have measurable : ∀ b, Past S (fun x => F (b,x)) := by
      intro b x y h
      have e : H ⟨a,b,x⟩ = H ⟨a,b,y⟩ := past b x y h
      simp only [F, e]
    rw [mul_assoc, ← uniform_mul]
    apply congrArg (mass v a * ·)
    refine (after_baseline hi F measurable).trans ?_
    apply congrArg uniform
    funext z
    by_cases hz : H ⟨a,z⟩ <;> simp [F, hz, uniform]
  · have no : ∀ z : Sample v c × Sample v c, ¬H ⟨c,z⟩ :=
      fun z h => hc (fixed ⟨c,z⟩ h)
    simp [no, uniform]

/-- Flip fair bits *after* both copies have been drawn. Every atom is
retained in this identity, whether or not its subsequent search succeeds. -/
theorem flip_after_draw (f : (∀ i, X i) → ℚ) :
    (∑ z : Outcome v, weight v z * uniform (fun s : ι → Bool =>
      f (forget v z.1 (pick s z.2.1 z.2.2)))) = uniform f := by
  rw [weighted, copies]
  refine Eq.trans ?_ (fair_switch v f)
  apply Fintype.sum_congr
  intro a
  apply congrArg (mass v a * ·)
  simp only [uniform, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm, mul_right_comm]

end AtomWeights

section Outside

variable {D : Type*} [Fintype D] {I : D → Type*} [∀ d, Fintype (I d)] [∀ d, DecidableEq (I d)]
  {X L : (d : D) → I d → Type*} [∀ d i, Fintype (X d i)]
  [∀ d i, Fintype (L d i)] [∀ d i, DecidableEq (L d i)]

/-- Put back the outside data. The intervals, marking spaces and label maps
may vary with them. The retained weights need not sum to one. -/
theorem retained (ρ : D → ℚ) (v : ∀ d i, X d i → L d i)
    (f : ∀ d, (∀ i, X d i) → ℚ) :
    (∑ d, ρ d * ∑ z : Outcome (v d), weight (v d) z * uniform (fun s : I d → Bool =>
      f d (forget (v d) z.1 (pick s z.2.1 z.2.2)))) = ∑ d, ρ d * uniform (f d) := by
  apply Fintype.sum_congr
  intro d
  exact congrArg (ρ d * ·) (flip_after_draw (v d) (f d))

end Outside

end Selmer.Exposure

#print axioms Selmer.Exposure.uniform_pi
#print axioms Selmer.Exposure.mass_pos
#print axioms Selmer.Exposure.conditional_pi
#print axioms Selmer.Exposure.copies_product
#print axioms Selmer.Exposure.marginals
#print axioms Selmer.Exposure.random_switch
#print axioms Selmer.Exposure.fair_switch
#print axioms Selmer.Exposure.copies_exposure
#print axioms Selmer.Exposure.conditional_next
#print axioms Selmer.Exposure.weight_le_one
#print axioms Selmer.Exposure.event_switch
#print axioms Selmer.Exposure.history_mass
#print axioms Selmer.Exposure.retained
