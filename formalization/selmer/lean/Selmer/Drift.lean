import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Finite rational probability trees for width-one localization tests.
A step may be inactive. Conditional on activity, the chance of going up
at height ≥ 2 is at most 1/8. Histories may be discarded at any time.
The mixture rule allows different continuation laws at the same height.
-/
set_option autoImplicit false
namespace Selmer.Drift

def factor : List ℚ → ℚ
  | [] => 1
  | a :: t => (1 - 5 * a / 16) * factor t

/-- Tail n t h q models total probability q of survival
and final height ≥ n from initial height h with lower bounds t on the activity probabilities. The actual
probability may depend on the history, up to 25/16 times the lower bound.
The discard rule counts a failed history with zero mass. -/
inductive Tail (n : ℕ) : List ℚ → ℕ → ℚ → Prop where
  | finish (h : ℕ) : Tail n [] h (if n ≤ h then 1 else 0)
  | discard (t : List ℚ) (h : ℕ) : Tail n t h 0
  | mix {t : List ℚ} {h : ℕ} {x y b : ℚ}
      (b0 : 0 ≤ b) (b1 : b ≤ 1) (left : Tail n t h x) (right : Tail n t h y) :
      Tail n t h (b * x + (1 - b) * y)
  | step {t : List ℚ} {h : ℕ} {f a b x y z : ℚ}
      (lo : f ≤ a) (hi : a ≤ 25/16 * f)
      (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1)
      (test : 2 ≤ h → b ≤ 1 / 8)
      (up : Tail n t (h + 1) x) (down : Tail n t (h - 1) y)
      (stay : Tail n t h z) :
      Tail n (f :: t) h (a * (b * x + (1 - b) * y) + (1 - a) * z)

def Valid (t : List ℚ) := ∀ a ∈ t, 0 ≤ a ∧ a ≤ 1

lemma bounds {t : List ℚ} (ht : Valid t) : 0 ≤ factor t ∧ factor t ≤ 1 := by
  induction t with
  | nil => simp [factor]
  | cons a t ih =>
    obtain ⟨ha,hb⟩ := ht a (by simp)
    obtain ⟨hx,hy⟩ := ih (fun x he => ht x (List.mem_cons_of_mem _ he))
    rw [factor]
    have hn : 0 ≤ 1 - 5 * a / 16 := by linarith
    have hm : 1 - 5 * a / 16 ≤ 1 := by linarith
    exact ⟨mul_nonneg hn hx, (mul_le_mul_of_nonneg_right hm hx).trans
      (by simpa using hy)⟩

lemma contraction (h : ℕ) (f a b : ℚ) (hf : 0 ≤ f)
    (lo : f ≤ a) (hi : a ≤ 25/16 * f) (a0 : 0 ≤ a) (b1 : b ≤ 1)
    (test : 2 ≤ h → b ≤ 1 / 8) :
    a * (b * 2^(h+1) + (1-b) * 2^(h-1)) + (1-a) * 2^h
      ≤ (1 - 5 * f / 16) * 2^h + 4 * f := by
  have hb := mul_le_mul_of_nonneg_left b1 a0
  rcases h with _|h
  · norm_num; linarith
  rcases h with _|h
  · norm_num; linarith
  have t := test (by omega)
  have hn : (0:ℚ) ≤ 2^(h+1) := pow_nonneg (by norm_num) _
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t hn) a0
  have he := mul_le_mul_of_nonneg_right lo hn
  simp only [Nat.add_sub_cancel, pow_succ] at ht he ⊢
  linarith only [ht, he, hf]

def risk (t : List ℚ) (h : ℕ) := factor t * 2^h + (1 - factor t) * (64 / 5)

lemma mix_le {x y u v b k : ℚ} (b0 : 0 ≤ b) (b1 : b ≤ 1)
    (hx : x * k ≤ u) (hy : y * k ≤ v) :
    (b * x + (1-b) * y) * k ≤ b * u + (1-b) * v := by
  rw [add_mul, mul_assoc, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hx b0)
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr b1))

theorem tail_bound {n h : ℕ} {t : List ℚ} {q : ℚ}
    (tree : Tail n t h q) (ht : Valid t) :
    q * 2^n ≤ risk t h := by
  induction tree with
  | finish h =>
    unfold risk
    simp only [factor, one_mul, sub_self, zero_mul, add_zero]
    split
    · rename_i hn
      rw [one_mul]
      exact pow_le_pow_right₀ (by norm_num) hn
    · rw [zero_mul]
      exact pow_nonneg (by norm_num) _
  | discard t h =>
    rw [zero_mul]
    obtain ⟨ha,hb⟩ := bounds ht
    exact add_nonneg (mul_nonneg ha (pow_nonneg (by norm_num) _))
      (mul_nonneg (sub_nonneg.mpr hb) (by norm_num))
  | @mix t h x y b b0 b1 _ _ ih jh =>
    apply (mix_le b0 b1 (ih ht) (jh ht)).trans
    exact le_of_eq (by ring)
  | @step t h f a b x y z lo hi a0 a1 b0 b1 test _ _ _ ih jh kh =>
    have ht' : Valid t := fun c hc => ht c (List.mem_cons_of_mem _ hc)
    apply (mix_le a0 a1 (mix_le b0 b1 (ih ht') (jh ht')) (kh ht')).trans
    have key := mul_le_mul_of_nonneg_left (contraction h f a b
      (ht f (by simp)).1 lo hi a0 b1 test) (bounds ht').1
    unfold risk
    rw [factor]
    linarith only [key]

lemma all_active (k : ℕ) : factor (List.replicate k 1) = (11 / 16 : ℚ)^k := by
  induction k with
  | zero => simp [factor]
  | succ k ih =>
    rw [List.replicate_succ, factor, ih, pow_succ]
    ring

/-- A uniform tail bound when all k tests are active and 5h ≤ 2k. -/
theorem uniform_tail {n h k : ℕ} {q : ℚ}
    (tree : Tail n (List.replicate k 1) h q) (start : 5*h ≤ 2*k) :
    q * 2^n ≤ 69 / 5 := by
  have hv : Valid (List.replicate k 1) := by
    intro a ha
    have eq := (List.mem_replicate.mp ha).2
    subst a
    norm_num
  have step := tail_bound tree hv
  unfold risk at step
  rw [all_active] at step
  have hf : 0 ≤ (11 / 16 : ℚ)^k := pow_nonneg (by norm_num) _
  have small : ((11 / 16 : ℚ)^k * 2^h)^5 ≤ 1 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k, Nat.mul_comm h]
    apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) start)
      (pow_nonneg (by norm_num) _)).trans
    rw [pow_mul, pow_mul, ← mul_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have key : (11 / 16 : ℚ)^k * 2^h ≤ 1 := by
    by_contra! bad
    exact (not_lt_of_ge small) (one_lt_pow₀ bad (by norm_num))
  linarith only [step, hf, key]

/-- At height two the p=3 ideal transition has upward probability 1/9. -/
example : Tail 3 [1] 2 (1 / 9) := by
  have h := Tail.step (n := 3) (h := 2) (f := 1) (a := 1) (b := 1/9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (.finish _) (.finish _) (.finish _)
  norm_num at h ⊢
  exact h

end Selmer.Drift
#print axioms Selmer.Drift.tail_bound
#print axioms Selmer.Drift.uniform_tail
