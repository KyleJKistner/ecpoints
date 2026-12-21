import Bridge.SilentConvolution
import Mathlib.Tactic.Linarith

/-!
# Replacement with imperfect prime counts

Each independent position may differ from its group law. Earlier errors
are discounted by a factor of five at each later silent position in the
SL₂(F₃) case. This prevents a loss growing with the number of positions.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

open scoped Classical
open Selmer Selmer.GroupLaw
namespace ECPoints.SilentThree

variable {A : Type*} [CommGroup A] [Fintype A]
    {f g h : A → ℚ}

def Probability {X : Type*} [Fintype X] (f : X → ℚ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1

theorem subgroup_prob (H : Subgroup A) : Probability (onSubgroup H) := by
  refine ⟨fun x => ?_,sum_on H⟩
  rw [onSubgroup]
  split
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact le_rfl

theorem flat_prob : Probability (flat A) := by
  rw [flat_eq]
  exact subgroup_prob _

theorem blend_prob (H : Subgroup A) {t : ℚ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    Probability (blend H t) := by
  refine ⟨fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (flat_prob.1 x))
    (mul_nonneg ht ((subgroup_prob H).1 x)),?_⟩
  unfold blend
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    flat_prob.2,(subgroup_prob H).2,mul_one,mul_one,sub_add_cancel]

theorem conv_prob (hf : Probability f) (hg : Probability g) :
    Probability (conv f g) := by
  refine ⟨fun _ => Finset.sum_nonneg (fun _ _ => mul_nonneg (hf.1 _) (hg.1 _)),?_⟩
  rw [sum_conv,hf.2,hg.2,mul_one]

omit [CommGroup A] in
theorem triangle (f g h : A → ℚ) : tv f h ≤ tv f g + tv g h := by
  rw [tv,tv,tv, ← add_div,← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun x _ => abs_sub_le _ (g x) _)) (by norm_num)

omit [CommGroup A] in
theorem tv_symm (f g : A → ℚ) : tv f g = tv g f := by
  unfold tv
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => abs_sub_comm ..)

theorem conv_comm (f g : A → ℚ) : conv f g = conv g f := by
  funext y
  apply Fintype.sum_equiv ((Equiv.inv A).trans (Equiv.mulRight y))
  intro x
  change f x * g (x⁻¹ * y) = g (x⁻¹*y) * f ((x⁻¹ * y)⁻¹ * y)
  rw [mul_inv_rev,inv_inv,mul_assoc,mul_comm x y,inv_mul_cancel_left,mul_comm]

theorem tv_right (hf : Probability f) (g h : A → ℚ) :
    tv (conv f g) (conv f h) ≤ tv g h := by
  have he : ∑ y, conv f (fun x => |g x - h x|) y = ∑ y, |g y - h y| := by
    rw [sum_conv,hf.2,one_mul]
  rw [tv,tv,← he]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro y _
  unfold conv
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum (fun x _ => by
    rw [← mul_sub,abs_mul,abs_of_nonneg (hf.1 x)])

theorem blend_change (hf : Probability f) (hg : Probability g)
    (H : Subgroup A) {t : ℚ} (ht : 0 ≤ t) :
    tv (conv (blend H t) f) (conv (blend H t) g) ≤ t * tv f g := by
  have distrib (u : A → ℚ) (hu : Probability u) (y : A) :
      conv (blend H t) u y = (1-t) * flat A y + t * conv (onSubgroup H) u y := by
    rw [conv_comm]
    unfold conv blend flat
    have he : ∑ x, u x * ((1-t)*(1/(Nat.card A : ℚ)) + t * onSubgroup H (x⁻¹*y)) =
        (∑ x, u x) * ((1-t)*(1/Nat.card A)) + t * ∑ x, u x * onSubgroup H (x⁻¹*y) := by
      rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [he, hu.2, one_mul, show ∑ x, u x * onSubgroup H (x⁻¹*y) =
      conv (onSubgroup H) u y from congrFun (conv_comm u (onSubgroup H)) y]
    rfl
  have he : tv (conv (blend H t) f) (conv (blend H t) g) =
      t * tv (conv (onSubgroup H) f) (conv (onSubgroup H) g) := by
    rw [tv,tv, ← mul_div_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [distrib f hf,distrib g hg,add_sub_add_left_eq_sub, ← mul_sub,
      abs_mul,abs_of_nonneg ht]
  rw [he]
  exact mul_le_mul_of_nonneg_left (tv_right (subgroup_prob H) f g) ht


/-- Product of the labels from positions 0 through n, under independent
laws which may all be different. -/
def draws (f : ℕ → A → ℚ) : ℕ → A → ℚ :=
  Nat.rec (motive := fun _ => A → ℚ) (f 0) (fun n => conv (f (n+1)))

theorem draws_zero (f : ℕ → A → ℚ) : draws f 0 = f 0 := rfl
theorem draws_succ (f : ℕ → A → ℚ) (n : ℕ) :
    draws f (n+1) = conv (f (n+1)) (draws f n) := rfl

theorem draws_prob (f : ℕ → A → ℚ) (n : ℕ) (hf : ∀ i ≤ n, Probability (f i)) :
    Probability (draws f n) := by
  induction n with
  | zero => exact hf 0 le_rfl
  | succ n ih =>
    rw [draws_succ]
    exact conv_prob (hf _ le_rfl) (ih fun i hi => hf i (hi.trans (Nat.le_succ _)))

theorem same_draws (f : A → ℚ) (n : ℕ) : draws (fun _ => f) n = repeated f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [draws_succ,repeated_succ,ih]

/-- A single step discounts errors already present while incurring the
full discrepancy for the new position. -/
theorem discount (H : Subgroup A) {t : ℚ} (ht : 0 ≤ t)
    (u : A → ℚ) (hf : Probability f) (hg : Probability g) :
    tv (conv u f) (conv (blend H t) g) ≤ tv u (blend H t) + t * tv f g := by
  apply (triangle _ (conv (blend H t) f) _).trans
  refine add_le_add ?_ (blend_change hf hg H ht)
  rw [conv_comm u, conv_comm (blend H t) f]
  exact tv_right hf _ _

/-- The comparison allows even the reference subgroups to vary by position. -/
theorem perturbation (f : ℕ → A → ℚ) (H : ℕ → Subgroup A) (n : ℕ)
    {t ε : ℚ} (ht : 0 ≤ t) (ht' : t < 1) (hε : 0 ≤ ε)
    (hf : ∀ i ≤ n, Probability (f i))
    (he : ∀ i ≤ n, tv (f i) (blend (H i) t) ≤ ε) :
    tv (draws f n) (draws (fun i => blend (H i) t) n) ≤ ε / (1-t) := by
  have heq : ε + t * (ε / (1-t)) = ε / (1-t) := by
    have hp : 0 < 1-t := sub_pos.mpr ht'
    field_simp
    ring
  induction n with
  | zero =>
    rw [draws_zero,draws_zero]
    apply (he 0 le_rfl).trans
    exact le_trans (le_add_of_nonneg_right (mul_nonneg ht
      (div_nonneg hε (sub_nonneg.mpr ht'.le)))) heq.le
  | succ n ih =>
    have hf' : ∀ i ≤ n, Probability (f i) := fun i hi => hf i (hi.trans (Nat.le_succ _))
    have hb (i : ℕ) (_ : i ≤ n) := blend_prob (H i) ht ht'.le
    rw [draws_succ,draws_succ]
    apply (discount (H (n+1)) ht _ (draws_prob f n hf') (draws_prob _ n hb)).trans
    refine (add_le_add (he _ le_rfl) (mul_le_mul_of_nonneg_left
      (ih hf' (fun i hi => he i (hi.trans (Nat.le_succ _)))) ht)).trans heq.le

variable {G : Type*} [Group G] [Finite G]
    (r : G →* M) (κ : G →* A) (hr : Function.Surjective r) (hκ : Function.Surjective κ)

include hr hκ in
/-- All errors in the individual prime laws are absorbed with a constant
independent of the number of selected positions and of the vector dimension. -/
theorem replacement (f : ℕ → A → ℚ) (n : ℕ) (e : Equiv.Perm A)
    {ε : ℚ} (hε : 0 ≤ ε) (hf : ∀ i ≤ n, Probability (f i))
    (he : ∀ i ≤ n, tv (f i) (law r κ) ≤ ε) :
    tv (draws f n ∘ e) (flat A) ≤ 2 / (3 * 5^(n+1)) + 5/4 * ε := by
  rw [relabel_tv]
  apply (triangle _ (repeated (law r κ) n) _).trans
  rw [add_comm (2 / (3 * 5^(n+1)) : ℚ)]
  refine add_le_add ?_ (discrepancy r κ hr hκ (Equiv.refl A) n)
  rw [exact_law r κ hr hκ] at he ⊢
  rw [← same_draws]
  refine (perturbation f (fun _ => N r κ) n (by norm_num : (0 : ℚ) ≤ 1/5)
    (by norm_num) hε hf he).trans ?_
  exact le_of_eq (by ring)

end ECPoints.SilentThree
#print axioms ECPoints.SilentThree.discount
#print axioms ECPoints.SilentThree.perturbation
#print axioms ECPoints.SilentThree.replacement
