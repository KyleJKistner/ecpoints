import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common ordering for all the residual lattice scores

At step j+1 choose any type whose count is still below its quota for
that time. This gives exact final multiplicities. Arbitrary bounded
signed weights have controlled discrepancy on every prefix, and
hence on every interval, simultaneously for a single order.
-/

noncomputable section
set_option autoImplicit false
namespace MRChecks.Balance

open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

def count (f : ℕ → I) (j : ℕ) (a : I) :=
  ∑ i ∈ range j, if f i = a then 1 else 0

theorem total (f : ℕ → I) (j : ℕ) : ∑ a, count f j a = j := by
  unfold count
  rw [sum_comm]
  simp

variable (N : I → ℕ)

def size := ∑ a, N a

def quota (j : ℕ) (a : I) : ℝ := j / (size N : ℝ) * N a

omit [DecidableEq I] in
theorem sum_quota (h : 0 < size N) (j : ℕ) : ∑ a, quota N j a = (j:ℝ) := by
  unfold quota
  rw [← mul_sum, ← Nat.cast_sum]
  exact div_mul_cancel₀ _ (ne_of_gt (by exact_mod_cast h : (0:ℝ) < size N))

omit [DecidableEq I] in
theorem quota_le (j k : ℕ) (le : j ≤ k) (a : I) : quota N j a ≤ quota N k a :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr le)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

def Balanced (t : ℕ) (f : ℕ → I) : Prop :=
  ∀ j ≤ t, ∀ a, count f j a ≤ N a ∧ (count f j a : ℝ) ≤ quota N j a + 1

theorem build [Nonempty I] (h : 0 < size N) (t : ℕ) (ht : t ≤ size N) :
    ∃ f, Balanced N t f := by
  induction t with
  | zero =>
    obtain ⟨a⟩ := ‹Nonempty I›
    exact ⟨fun _ => a,by intro j hj b; have := Nat.eq_zero_of_le_zero hj; subst j; simp [count,quota]⟩
  | succ t ih =>
    obtain ⟨f,hf⟩ := ih (Nat.le_of_succ_le ht)
    have miss : ∃ a, (count f t a : ℝ) < quota N (t+1) a := by
      by_contra! bad
      have q := Finset.sum_le_sum (s := univ) fun a _ => bad a
      rw [sum_quota N h,← Nat.cast_sum,total] at q
      exact (Nat.not_succ_le_self t) (Nat.cast_le.mp q)
    obtain ⟨a,ha⟩ := miss
    let g := Function.update f t a
    have prev (j : ℕ) (hj : j ≤ t) (b : I) : count g j b = count f j b := by
      apply sum_congr rfl
      intro i hi
      have lt : i < t := lt_of_lt_of_le (mem_range.mp hi) hj
      simp [g,lt.ne]
    refine ⟨g,?_⟩
    intro j hj b
    by_cases low : j ≤ t
    · rw [prev _ low]
      exact hf j low b
    have eq : j = t+1 := by omega
    subst j
    have next : count g (t+1) b = count f t b + if a=b then 1 else 0 := by
      rw [← prev t le_rfl,count,count,sum_range_succ]
      simp [g]
    rw [next]
    by_cases same : a = b
    · subst b
      have top : quota N (t+1) a ≤ (N a:ℝ) := by
        have q := quota_le N _ _ ht a
        have nz : (size N:ℝ) ≠ 0 := by exact_mod_cast h.ne'
        simpa [quota,div_self nz] using q
      simp only [ite_true,Nat.cast_add,Nat.cast_one]
      exact ⟨Nat.cast_lt.mp (ha.trans_le top),add_le_add_left ha.le _⟩
    · simp only [same,↓reduceIte,add_zero]
      exact ⟨(hf t le_rfl b).1,(hf t le_rfl b).2.trans
        (add_le_add_left (quota_le N t (t+1) (Nat.le_succ _) b) _)⟩

theorem exact_end (f : ℕ → I) (h : Balanced N (size N) f) :
    count f (size N) = N := by
  funext a
  apply le_antisymm (h _ le_rfl a).1
  by_contra! hn
  have lt : ∑ b, count f (size N) b < size N := sum_lt_sum
    (fun b _ => (h _ le_rfl b).1) ⟨a,mem_univ _,hn⟩
  rw [total] at lt
  exact lt_irrefl _ lt


theorem total_weight (f : ℕ → I) (j : ℕ) (w : I → ℝ) :
    ∑ a, (count f j a : ℝ) * w a = ∑ i ∈ range j, w (f i) := by
  simp only [count, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  simp

omit [DecidableEq I] in
theorem signed (e w : I → ℝ) {D : ℝ} (hw : ∀ a, |w a| ≤ D)
    (zero : ∑ a, e a = 0) (upper : ∀ a, e a ≤ 1) :
    |∑ a, e a * w a| ≤ (Fintype.card I : ℝ) * (2 * D) := by
  have plus (a) : e a * (D+w a) ≤ 2*D :=
    (mul_le_of_le_one_left (by linarith [(abs_le.mp (hw a)).1]) (upper a)).trans
      (by linarith [(abs_le.mp (hw a)).2])
  have minus (a) : e a * (D-w a) ≤ 2*D :=
    (mul_le_of_le_one_left (by linarith [(abs_le.mp (hw a)).2]) (upper a)).trans
      (by linarith [(abs_le.mp (hw a)).1])
  have p := sum_le_sum (s := univ) fun a _ => plus a
  have n := sum_le_sum (s := univ) fun a _ => minus a
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,zero,zero_mul,zero_add,
    zero_sub,sum_const,card_univ,nsmul_eq_mul] at p n
  simpa only [mul_assoc] using (abs_le.mpr ⟨neg_le.mp n,p⟩)

theorem prefix_bound (h : 0 < size N) (f : ℕ → I) (order : Balanced N (size N) f)
    (j : ℕ) (hj : j ≤ size N) (w : I → ℝ) {D : ℝ} (hw : ∀ a, |w a| ≤ D) :
    |(∑ i ∈ range j, w (f i)) - (j / (size N : ℝ)) * ∑ a, (N a:ℝ) * w a| ≤
    (Fintype.card I : ℝ) * (2 * D) := by
  let e (a : I) := (count f j a:ℝ) - quota N j a
  have hz : ∑ a, e a = 0 := by
    unfold e
    rw [sum_sub_distrib, ← Nat.cast_sum,total,sum_quota N h,sub_self]
  have hu (a) : e a ≤ 1 := by
    unfold e
    linarith [(order j hj a).2]
  have result := signed e w hw hz hu
  unfold e quota at result
  simp only [sub_mul,sum_sub_distrib, mul_assoc, ← mul_sum,total_weight] at result
  exact result

/-- One common order handles all intervals and all weights simultaneously. -/
theorem exists_order [Nonempty I] (h : 0 < size N) :
    ∃ f : ℕ → I, count f (size N) = N ∧
      ∀ i j, i ≤ j → j ≤ size N → ∀ (w : I → ℝ) (D : ℝ), (∀ a, |w a| ≤ D) →
      |(∑ t ∈ Ico i j, w (f t)) - ((j:ℝ) - i) / size N * ∑ a, (N a:ℝ) * w a| ≤
          (Fintype.card I : ℝ) * (4 * D) := by
  obtain ⟨f,hf⟩ := build N h (size N) le_rfl
  refine ⟨f,exact_end N f hf,?_⟩
  intro i j le hj w D hw
  have a := abs_le.mp (prefix_bound N h f hf i (le.trans hj) w hw)
  have b := abs_le.mp (prefix_bound N h f hf j hj w hw)
  rw [sum_Ico_eq_sub _ le,sub_div,sub_mul]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end MRChecks.Balance
#print axioms MRChecks.Balance.exists_order
