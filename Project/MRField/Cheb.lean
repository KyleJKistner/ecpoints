import MRField.LogScore
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-!
# Elementary Chebyshev bounds and the upper count
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Euler
open Finset Real
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {X : ℝ}

variable {A : ℝ}

/-- Upper bounds valid down to zero, for a finite set of labels. -/
structure Upper (q w : V → ℝ) (D : Finset V) (A : ℝ) : Prop where
  size : ∀ v, 1 < q v
  nonneg : ∀ v ∈ D, 0 ≤ w v
  pos : 0 < A
  bound : ∀ X : ℝ, 0 < X → theta q w D X ≤ A * X

namespace Upper
variable (u : Upper q w D A)
include u

theorem one (v : V) : 1 ≤ q v := (u.size v).le
theorem positive (v : V) : 0 < q v := zero_lt_one.trans (u.size v)

theorem sub {E : Finset V} (hs : E ⊆ D) : Upper q w E A where
  size := u.size
  nonneg v hv := u.nonneg v (hs hv)
  pos := u.pos
  bound x hx := (theta_mono u.one u.nonneg hs x).trans (u.bound x hx)

theorem harmonic_one : 1 ≤ harmonic q w D :=
  one_le_prod₀ fun v hv => le_add_of_nonneg_right
    (div_nonneg (u.nonneg _ hv) (u.positive v).le)

theorem harm_pos : 0 < harmonic q w D := zero_lt_one.trans_le u.harmonic_one

theorem score_upper (hx : 0 < X) : score q w D X ≤ A * X * harmonic q w D := by
  rw [double u.one,expand,mul_sum]
  apply sum_le_sum
  intro t ht
  have hw := val_nonneg (fun i hi => u.nonneg i (mem_powerset.mp ht hi))
  refine le_trans (mul_le_mul_of_nonneg_left ((u.sub (show D \ t ⊆ D from sdiff_subset)).bound _
    (div_pos hx (val_pos u.one t))) hw) ?_
  exact le_of_eq (by ring)

theorem score_log : score q w D X ≤ mass q w D X * log X := by
  unfold score mass
  rw [sum_mul]
  apply sum_le_sum
  intro s hs
  obtain ⟨sub,le⟩ := mem_window.mp hs
  exact mul_le_mul_of_nonneg_left (log_le_log (val_pos u.one s) le)
    (val_nonneg fun i hi => u.nonneg i (sub hi))

theorem upper (hx : 0 < X) :
    mass q w D X * log X ≤ (A+1) * X * harmonic q w D := by
  have loss : mass q w D X * log X - score q w D X ≤ X * harmonic q w D := by
    rw [mass,score,sum_mul,← sum_sub_distrib,expand,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show window q D X ⊆ D.powerset from filter_subset _ _)
      (fun s hs _ => mul_nonneg hx.le (div_nonneg (val_nonneg fun i hi =>
        u.nonneg i (mem_powerset.mp hs hi)) (val_pos u.one _).le)))
    apply sum_le_sum
    intro s hs
    have hv := val_pos u.one s
    rw [← mul_sub,← log_div hx.ne' hv.ne']
    have hw := val_nonneg fun i hi => u.nonneg i ((mem_window.mp hs).1 hi)
    exact (mul_le_mul_of_nonneg_left (log_le_self (div_pos hx hv).le) hw).trans_eq (by ring)
  linarith [u.score_upper hx]

theorem dyadic (j : ℕ) :
    logDerivative q w (below q D (2 ^ j)) ≤ (2 * A) * j := by
  induction j with
  | zero =>
    have e : below q D 1 = ∅ := eq_empty_of_forall_notMem (fun v h =>
      (u.size v).not_ge (mem_below.mp h).2)
    simp [e,logDerivative]
  | succ j ih =>
    let z := (2 : ℝ) ^ j
    have hz : 0 < z := by unfold z; positivity
    have hsub : below q D z ⊆ below q D (z*2) := fun v h =>
      mem_below.mpr ⟨(mem_below.mp h).1,(mem_below.mp h).2.trans (by linarith)⟩
    have incr : logDerivative q w (below q D (z*2)) -
        logDerivative q w (below q D z) ≤ 2 * A := by
      rw [logDerivative,logDerivative,← sum_sdiff_eq_sub hsub]
      refine le_trans (b := theta q w D (z*2) / z) ?_ ?_
      · rw [theta,sum_div]
        apply le_trans _ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (t := below q D z))
          (fun v hv _ => div_nonneg (atom_nonneg u.one (u.nonneg _ (mem_below.mp hv).1)) hz.le))
        apply sum_le_sum
        intro v hv
        obtain ⟨ha,hb⟩ := mem_sdiff.mp hv
        have hD := (mem_below.mp ha).1
        have hl : z ≤ q v := le_of_not_ge fun e => hb (mem_below.mpr ⟨hD,e⟩)
        exact div_le_div_of_nonneg_left (atom_nonneg u.one (u.nonneg v hD)) hz hl
      · rw [div_le_iff₀ hz]
        exact (u.bound _ (by positivity)).trans_eq (by ring)
    rw [pow_succ,Nat.cast_succ]
    change logDerivative q w (below q D (z*2)) ≤ _
    change logDerivative q w (below q D z) ≤ _ at ih
    linarith

theorem derivative (hx : 2 ≤ X) (ht : ∀ v ∈ D, q v ≤ X) :
    logDerivative q w D ≤ (4 * A / log 2) * log X := by
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (show 1 ≤ X by linarith) (one_lt_two (α := ℝ))
  have he : below q D (2^(j+1)) = D := filter_true_of_mem (fun v hv => (ht v hv).trans hj'.le)
  have ub := u.dyadic (j+1)
  rw [he,Nat.cast_succ] at ub
  have lo := log_le_log (by positivity) hj
  rw [log_pow] at lo
  have hlo := log_le_log (by norm_num) hx
  refine ub.trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (log_pos one_lt_two)]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add lo hlo) u.pos.le]

end Upper
end MRField.Euler
#print axioms MRField.Euler.Upper.upper
