import Selmer.WidthTwo
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity

/-!
# Contraction on each parity class

It suffices to compare neighboring heights of equal parity. Under a single
application of the archived width-one operator P the normalized difference
contracts by exactly 1/q in the worst case. No hitting-time estimate or
limit theorem for countable Markov chains is required.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ECPoints.Mixing
open Selmer.WidthTwo

variable {q : ℚ} {f : ℕ → ℚ} (hq : 1 < q)

def Delta (q c : ℚ) (f : ℕ → ℚ) : Prop :=
  ∀ i, |f (i+2) - f i| ≤ c*q^i

include hq in
theorem contract {c : ℚ} (hf : Delta q c f) : Delta q (c/q) (P q f) := by
  have hp : 0 < q := by linarith
  intro i
  cases i with
  | zero =>
    have he : P q f 2 - P q f 0 = (1/q^2) * (f 3 - f 1) := by
      simp [P]
      ring
    rw [he,abs_mul,abs_of_pos (by positivity : 0 < 1/q^2)]
    refine (mul_le_mul_of_nonneg_left (hf 1) (by positivity)).trans ?_
    apply le_of_eq
    field_simp
  | succ i =>
    have he : P q f (i+1+2) - P q f (i+1) =
        1/q^(i+1+2) * (f (i+2+2) - f (i+2)) +
        (1-1/q^(i+1)) * (f (i+2) - f i) := by
      simp only [P,Nat.add_sub_cancel,show i+1+2-1=i+2 by omega]
      ring
    have hd : 0 ≤ 1-1/q^(i+1) :=
      sub_nonneg.mpr (div_le_self (by norm_num) (one_le_pow₀ hq.le))
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1/q^(i+1+2)),abs_of_nonneg hd]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hf (i+2)) (by positivity))
      (mul_le_mul_of_nonneg_left (hf i) hd)).trans ?_
    apply le_of_eq
    rw [pow_add q (i+1) 2,pow_add q i 2,pow_succ]
    field_simp
    ring

include hq in
theorem iterate (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (n : ℕ) :
    Delta q (1/q^n) ((P q)^[n] f) := by
  induction n with
  | zero =>
    intro i
    simp only [pow_zero,div_one,one_mul,Function.iterate_zero_apply]
    apply le_trans _ (one_le_pow₀ hq.le)
    rw [abs_le]
    constructor <;> linarith [(hf i).1,(hf i).2,(hf (i+2)).1,(hf (i+2)).2]
  | succ n ih =>
    rw [pow_succ,show 1/(q^n*q)=(1/q^n)/q by ring,Function.iterate_succ_apply']
    exact contract hq ih

include hq in
theorem telescope {n : ℕ} (hf : Delta q (1/q^n) f) (i m : ℕ) :
    (q^2-1)*q^n * |f (i+2*m) - f i| ≤ q^(i+2*m) - q^i := by
  have hp : 0 < q := by linarith
  have hg : 0 < q^2-1 := by nlinarith
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    let j := i+2*m
    have h := (abs_sub_le (f (j+2)) (f j) (f i)).trans
      (add_le_add_left (hf j) _)
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (q^2-1)*q^n)).trans ?_
    rw [mul_add]
    have he : (q^2-1)*q^n * (1/q^n*q^j) = q^(j+2) - q^j := by
      rw [pow_add]
      field_simp
      ring
    rw [he]
    change _ ≤ q^(j+2) - q^i
    exact le_trans (add_le_add le_rfl ih) (le_of_eq (by unfold j; ring))

include hq in
theorem parity {n : ℕ} (hf : Delta q (1/q^n) f) {i j : ℕ}
    (he : i % 2 = j % 2) :
    (q^2-1)*q^n * |f j - f i| ≤ |q^j - q^i| := by
  rcases le_total i j with h | h
  · refine le_trans ?_ (le_abs_self _)
    obtain ⟨m,rfl⟩ : ∃ m, j = i + 2*m := ⟨j/2-i/2,by omega⟩
    exact telescope hq hf i m
  · rw [abs_sub_comm,abs_sub_comm (q^j)]
    refine le_trans ?_ (le_abs_self _)
    obtain ⟨m,rfl⟩ : ∃ m, i = j + 2*m := ⟨i/2-j/2,by omega⟩
    exact telescope hq hf j m

include hq in
theorem distance (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (n : ℕ) {i j : ℕ}
    (he : i % 2 = j % 2) :
    |(P q)^[n] f j - (P q)^[n] f i| ≤ |q^j - q^i| / ((q^2-1)*q^n) := by
  have hp : 0 < q := by linarith
  have hg : 0 < q^2-1 := by nlinarith
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact parity hq (iterate hq hf n) he

include hq in
theorem unit_interval (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (n i : ℕ) :
    0 ≤ (P q)^[n] f i ∧ (P q)^[n] f i ≤ 1 := by
  induction n generalizing i with
  | zero => exact hf i
  | succ n ih =>
    have hp : 0 < q := by linarith
    have hd : 0 ≤ 1-1/q^i := sub_nonneg.mpr (div_le_self (by norm_num) (one_le_pow₀ hq.le))
    have hu : 0 ≤ 1/q^i := by positivity
    rw [Function.iterate_succ_apply',P]
    exact ⟨add_nonneg (mul_nonneg hu (ih _).1) (mul_nonneg hd (ih _).1),
      (add_le_add (mul_le_mul_of_nonneg_left (ih _).2 hu)
        (mul_le_mul_of_nonneg_left (ih _).2 hd)).trans (by linarith)⟩

end ECPoints.Mixing
#print axioms ECPoints.Mixing.distance
