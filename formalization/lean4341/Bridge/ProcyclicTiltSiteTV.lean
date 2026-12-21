import Bridge.PowerLocalConditioning
import Bridge.ProcyclicTiltProjection

/-!
# Transfer bounded costs with total variation and project unused coordinates
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal.Conditioning

variable {X A B : Type} [Fintype X] [Fintype A] [Fintype B]

theorem average [Nonempty X] (r : X → A) (g : A → ℝ) :
    (∑ x, g (r x)) = Fintype.card X * ∑ y, prob (fun x => r x = y) * g y := by
  have hp : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  symm
  rw [mul_sum]
  have step (y) :
      (Fintype.card X : ℝ) * (prob (fun x => r x = y) * g y) =
        ∑ x, if r x = y then g y else 0 := by
    rw [prob,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype,
      ← mul_assoc,mul_div_cancel₀ _ hp,← sum_filter,sum_const,nsmul_eq_mul]
  simp_rw [step]
  rw [sum_comm]
  simp

theorem vary (q u g : A → ℝ) (norm : ∑ y, q y = ∑ y, u y)
    (bounds : ∀ y, 0 ≤ g y ∧ g y ≤ 1) :
    (∑ y, q y * g y) ≤ (∑ y, u y * g y) + (∑ y, |q y - u y|) / 2 := by
  have step (y) : 2 * (q y * g y - u y * g y) ≤ q y - u y + |q y - u y| := by
    obtain ⟨hn,ho⟩ := bounds y
    rcases le_total (q y) (u y) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [mul_le_mul_of_nonneg_right h hn]
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left ho (sub_nonneg.mpr h)]
  have h := sum_le_sum (s := univ) fun y _ => step y
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,norm,sub_self,zero_add] at h
  linarith only [h]


theorem tv [Nonempty X] [Nonempty A] (r : X → A) (g : A → ℝ)
    (bounds : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    {c ε : ℝ} (total : ∑ y, g y ≤ Fintype.card A * c)
    (dist : (∑ y, |prob (fun x => r x = y) - 1/(Fintype.card A:ℝ)|) / 2 ≤ ε) :
    ∑ x, g (r x) ≤ Fintype.card X * (c + ε) := by
  have hp : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have norm : ∑ y, prob (fun x => r x = y) = ∑ _ : A, 1/(Fintype.card A:ℝ) := by
    have h := average r (fun _ => 1)
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    apply mul_left_cancel₀ hp.ne'
    rw [← h,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ ha.ne',mul_one]
  have h : ∑ y, 1/(Fintype.card A:ℝ) * g y ≤ c := by
    rw [← mul_sum,one_div,inv_mul_le_iff₀ ha]
    exact total
  rw [average r]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  exact (vary _ _ _ norm bounds).trans (add_le_add h dist)

theorem project (q : Projection A B) (g : B → ℝ)
    {c : ℝ} (total : ∑ y, g y ≤ Fintype.card B * c) :
    ∑ x, g (q.read x) ≤ Fintype.card A * c := by
  have hs : ((univ : Finset A) : Set A).MapsTo q.read (univ : Finset B) :=
    fun _ _ => mem_univ _
  have step (b : B) : ∑ a ∈ univ.filter (fun a => q.read a = b), g (q.read a) =
      q.k * g b := by
    refine (sum_congr rfl fun a h => congrArg g (mem_filter.mp h).2).trans ?_
    rw [sum_const,q.regular,nsmul_eq_mul]
  rw [← sum_fiberwise_of_maps_to hs]
  simp_rw [step]
  rw [← mul_sum,q.size,Nat.cast_mul,mul_comm (Fintype.card B : ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left total (Nat.cast_nonneg _)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.average
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.vary
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.tv
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.project
