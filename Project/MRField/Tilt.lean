import MRField.Scale

/-!
# Exponential tilting in the finite Euler product

No independence assumption is made on the prime factors under the
conductor cutoff. A single upper count with changed weights controls
the tail in either direction.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MRField.Euler
open Finset Real Filter
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {A c H X : ℝ}

def count (B s : Finset V) : ℝ := (s ∩ B).card

def tilt (w : V → ℝ) (B : Finset V) (t : ℝ) (v : V) : ℝ :=
  if v ∈ B then exp t * w v else w v

def chance (q w : V → ℝ) (v : V) := w v / (q v + w v)
def mean (q w : V → ℝ) (B : Finset V) := ∑ v ∈ B, chance q w v

def event (q w : V → ℝ) (D : Finset V) (X : ℝ) (P : Finset V → Prop) :=
  ∑ s ∈ (window q D X).filter P, val w s

theorem tilt_val (w : V → ℝ) (B : Finset V) (t : ℝ) (s : Finset V) :
    val (tilt w B t) s = exp (t * count B s) * val w s := by
  induction s using Finset.induction_on with
  | empty => simp [val,count]
  | @insert v s hv ih =>
    rw [val_insert hv,val_insert hv,ih]
    by_cases h : v ∈ B
    · have hc : count B (insert v s) = count B s + 1 := by
        simp [count,insert_inter_of_mem h,hv]
      rw [hc,mul_add,mul_one,exp_add,tilt,ite_eq_left h]
      ring
    · have hc : count B (insert v s) = count B s := by
        simp [count,insert_inter_of_notMem h]
      rw [hc,tilt,ite_eq_right h]
      ring

theorem upper_change (u : Upper q w D A) (B : Finset V) (t : ℝ) :
    Upper q (tilt w B t) D ((exp t + 1) * A) := by
  refine ⟨u.size,?_,mul_pos (by positivity) u.pos,?_⟩
  · intro v hv
    unfold tilt
    split
    · exact mul_nonneg (exp_pos _).le (u.nonneg _ hv)
    exact u.nonneg _ hv
  intro X hx
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (u.bound _ hx)
    (by positivity : 0 ≤ exp t + 1))
  rw [theta,theta,mul_sum]
  apply sum_le_sum
  intro v hv
  have hn := u.nonneg _ (mem_below.mp hv).1
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (u.one v))
  unfold tilt
  split
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hn
  exact le_mul_of_one_le_left hn (le_add_of_nonneg_left (exp_pos _).le)

theorem harmonic_change (u : Upper q w D A) {B : Finset V} (hb : B ⊆ D) (t : ℝ) :
    harmonic q (tilt w B t) D ≤ harmonic q w D * exp ((exp t - 1) * mean q w B) := by
  let g := fun v => if v ∈ B then (exp t - 1) * chance q w v else 0
  have e : ∑ v ∈ D, g v = (exp t - 1) * mean q w B := by
    have he : D.filter (· ∈ B) = B := by
      ext v
      rw [mem_filter]
      exact and_iff_right_of_imp fun h => hb h
    unfold g
    rw [← sum_filter,he,mean,mul_sum]
  rw [← e,exp_sum,harmonic,harmonic,← prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro v hv
    exact add_nonneg zero_le_one
      (div_nonneg ((upper_change u B t).nonneg _ hv) (u.positive v).le)
  intro v hv
  have hq := u.positive v
  have hw := u.nonneg _ hv
  by_cases h : v ∈ B
  · rw [show g v = (exp t - 1) * chance q w v by simp [g,h]]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _)
      (by positivity : 0 ≤ 1 + w v / q v))
    rw [tilt,ite_eq_left h,chance]
    have hqw := add_pos_of_pos_of_nonneg hq hw
    exact le_of_eq (by field_simp; ring)
  simp [g,tilt,h]

end MRField.Euler
#print axioms MRField.Euler.harmonic_change
