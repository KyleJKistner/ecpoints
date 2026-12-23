import MRField.Scales

/-!
# Two estimates uniform in a finite set of primes

The upper tail works on any initial segment. The lower tail will
distinguish a particular choice of local character at a prime.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MRField.Euler
open Finset Real Filter
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {A c H X : ℝ}

variable {T U M : ℝ} {g : V → ℝ}

def major (A H : ℝ) := (exp 1 - 1) * (Upper.baseline A H + 6*slope A) + 1

theorem major_pos (ha : 0 < A) (hh : 2 ≤ H) : 0 < major A H := by
  have h := sub_pos.mpr (one_lt_exp_iff.mpr zero_lt_one)
  have hp := one_lt_two.trans_le hh
  unfold major Upper.baseline slope
  positivity

def highCost (A T U : ℝ) := ((exp 1 + 1)*A + 1)*T*U

theorem many (b : Control q w D X T A U) (hh : 2 ≤ H) (hq : ∀ v, 2 ≤ q v)
    {B : Finset V} {i : ℕ} (hi : 1 ≤ i) (hb : B ⊆ below q D (edge H (i+2))) :
    event q w D (T*X) (fun s => major A H * i < count B s) ≤
      highCost A T U * exp (-(i:ℝ)) * mass q w D X := by
  have ha := b.upper.pos
  have hp := zero_lt_one.trans (one_lt_two.trans_le hh)
  have hc : 0 < slope A := by unfold slope; positivity
  have hd : 0 < Upper.baseline A H := by unfold Upper.baseline; positivity
  have hi' : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  have hB : B ⊆ D := hb.trans (filter_subset _ _)
  have hm : mean q w B ≤ (Upper.baseline A H + 6*slope A) * i := by
    apply (mean_hi b.upper hB).trans
    apply (reciprocal_mono (b.upper.sub (filter_subset _ _)) hb).trans
    refine (b.upper.high_clock hh hq (i+2)).trans ?_
    push_cast
    nlinarith
  have h := b.tail hB 1 (major A H*i) (P := fun s => major A H * i < count B s)
    (fun s _ hs => by simpa only [one_mul] using hs.le)
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg b.upper.nonneg _ _)
  have ht := zero_lt_one.trans_le b.scale
  have hu := b.pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  unfold major
  linarith [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr (one_le_exp_iff.mpr zero_le_one))]

def minor (c H M : ℝ) := (1 - exp (-1)) * (c/(4*log H)) / (1+M) / 2

theorem minor_pos (hc : 0 < c) (hh : 1 < H) (hm : 0 ≤ M) : 0 < minor c H M := by
  have h := sub_pos.mpr (exp_lt_one_iff.mpr (show (-1:ℝ) < 0 by norm_num))
  have hlog := log_pos hh
  unfold minor
  positivity

def reduce (w g : V → ℝ) (v : V) := (w v - g v) + exp (-1) * g v

theorem few (b : Control q w D X T A U) (hm : 0 ≤ M) (hw : ∀ v ∈ D, w v ≤ M)
    (hg : ∀ v ∈ D, 0 ≤ g v ∧ g v ≤ w v) (hh : 1 < H) (hc : 0 < c) (ha : 2*A ≤ c*H)
    (i : ℕ) (hl : ∀ y, H ≤ y → y ≤ edge H i → c * y ≤ theta q g D y) :
    exp (minor c H M * i) * mass q (reduce w g) D (T*X) ≤
      ((A+1)*T*U) * exp (-(minor c H M * i)) * mass q w D X := by
  let d := 1 - exp (-1)
  have hd : 0 < d := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  have h₀ (v) (hv : v ∈ D) : 0 ≤ d * g v := mul_nonneg hd.le (hg v hv).1
  have h₁ (v) (hv : v ∈ D) : 0 ≤ reduce w g v := add_nonneg
    (sub_nonneg.mpr (hg v hv).2) (mul_nonneg (exp_pos _).le (hg v hv).1)
  have e (v) : reduce w g v + d * g v = w v := by unfold reduce d; ring
  have ha' := b.upper.shrink (g := reduce w g)
    (fun v hv => ⟨h₁ v hv,(le_add_of_nonneg_right (h₀ v hv)).trans_eq (e v)⟩)
  have dec := harmonic_decrease (g := fun v => d * g v) b.upper hm hw h₀ h₁
    (fun v _ => (e v).le)
  have hr : reciprocal q (fun v => d * g v) D = d * reciprocal q g D := by
    simp only [reciprocal,mul_sum,mul_div_assoc]
  rw [hr] at dec
  have hl' := (b.upper.shrink hg).low_clock hh hc ha i hl
  have hi := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl' hd.le)
    (by positivity : 0 ≤ 1 + M)
  apply (mul_le_mul_of_nonneg_left (b.compare ha' dec) (exp_pos _).le).trans
  rw [← mul_assoc,← mul_assoc,mul_comm (exp _),mul_assoc _ (exp _) (exp _),← exp_add]
  have ht := zero_lt_one.trans_le b.scale
  have hu := b.pos
  have hA := b.upper.pos
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg b.upper.nonneg _ _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  unfold minor
  unfold d at hi ⊢
  rw [← mul_assoc,mul_div_right_comm] at hi
  linarith only [hi]

end MRField.Euler
#print axioms MRField.Euler.many
#print axioms MRField.Euler.few
