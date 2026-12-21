import Selmer.LineLaw

/-!
# Existence and uniqueness of the Poisson model

The square of a positive parameter is the Poisson mean. A cutoff is
derived from order completeness. Beyond twice the mean, each successive
weight is at most half its predecessor. Normalization and event
probabilities can therefore be constructed from suprema of finite sums.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Line.Poisson
open Finset
open scoped Classical

namespace Series

variable {F : Type*} [Field F]

def term (b : F) : ℕ → F
  | 0 => 1
  | n+1 => b^2 * term b n / ((n : F)+1)

def total (b : F) (K : ℕ) : F := ∑ i ∈ range K, term b i

section Order
variable [LinearOrder F] [IsStrictOrderedRing F] (b : F)

theorem step (n : ℕ) : ((n : F)+1) * term b (n+1) = b^2 * term b n := by
  rw [term]
  exact mul_div_cancel₀ _ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one).ne'

theorem nonneg (n : ℕ) : 0 ≤ term b n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [term]
    exact div_nonneg (mul_nonneg (sq_nonneg _) ih)
      (add_nonneg (Nat.cast_nonneg _) zero_le_one)

theorem halve (n : ℕ) (large : 2*b^2 ≤ (n : F)) :
    2 * term b (n+1) ≤ term b n := by
  apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
  have l := mul_le_mul_of_nonneg_right large (nonneg b n)
  have q := nonneg b n
  linarith only [step b n,l,q]

theorem increasing : Monotone (total b) := by
  intro n m h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => nonneg b i)

theorem bound {N : ℕ} (cut : 2*b^2 ≤ (N : F)) (K : ℕ) :
    total b K ≤ total b N + 2 * term b N := by
  have nn : ∀ n, 0 ≤ 2 * term b n := fun n => mul_nonneg (by norm_num) (nonneg b n)
  rcases le_total K N with hk|hk
  · exact (increasing b hk).trans (le_add_of_nonneg_right (nn N))
  have h : total b K + 2 * term b K ≤ total b N + 2 * term b N := by
    induction K, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have d := halve b n (cut.trans (Nat.cast_le.mpr hn))
      have e : total b (n+1) = total b n + term b n := sum_range_succ _ _
      linarith only [d,e,ih]
  exact (le_add_of_nonneg_right (nn K)).trans h

end Order
section Complete
variable [ConditionallyCompleteLinearOrder F] [IsStrictOrderedRing F]

theorem cutoff (x : F) : ∃ N : ℕ, x ≤ (N : F) := by
  by_contra no
  let S := Set.range (fun i : ℕ => (i : F))
  have bounded : BddAbove S := by
    refine ⟨x,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (not_le.mp (fun h => no ⟨i,h⟩)).le
  have sup : IsLUB S (sSup S) := isLUB_csSup (Set.range_nonempty _) bounded
  have h : sSup S ≤ sSup S - 1 := by
    apply sup.2
    rintro _ ⟨i,rfl⟩
    rw [le_sub_iff_add_le,← Nat.cast_succ]
    exact sup.1 ⟨i.succ,rfl⟩
  exact (not_lt_of_ge h) (sub_lt_self _ zero_lt_one)

variable (b : F)

def scale : F := sSup (Set.range (total b))

theorem least : IsLUB (Set.range (total b)) (scale b) := by
  obtain ⟨N,cut⟩ := cutoff (2*b^2)
  refine isLUB_csSup (Set.range_nonempty _) ⟨total b N + 2 * term b N,?_⟩
  rintro _ ⟨K,rfl⟩
  exact bound b cut K

theorem positive : 0 < scale b := by
  have h : total b 1 ≤ scale b := (least b).1 (Set.mem_range_self 1)
  exact lt_of_lt_of_le (by simp [total,term]) h

def weights : Weights b where
  w i := term b i / scale b
  nonneg i := div_nonneg (nonneg b i) (positive b).le
  step i := by rw [← mul_div_assoc,step,mul_div_assoc]
  total K := by
    simp only [div_eq_mul_inv]
    rw [← sum_mul,← div_eq_mul_inv,div_le_iff₀ (positive b),one_mul]
    exact (least b).1 (Set.mem_range_self K)


def readings (A : ℕ → Prop) : Set F :=
  {x | ∃ K : ℕ, b^2 ≤ (K : F) ∧ x = (weights b).test K A}

def measure (A : ℕ → Prop) : F := sSup (readings b A)

theorem measure_lub (A : ℕ → Prop) : IsLUB (readings b A) (measure b A) := by
  obtain ⟨N,cut⟩ := cutoff (b^2)
  refine isLUB_csSup ⟨_,N,cut,rfl⟩ ⟨1,?_⟩
  rintro x ⟨K,_,rfl⟩
  refine le_trans (sum_le_sum ?_) ((weights b).total K)
  intro i _
  by_cases h : A i
  · simp [Weights.bit,h]
  · simpa only [Weights.bit,if_neg h,zero_mul] using (weights b).nonneg i

theorem sum_scale (K : ℕ) :
    (weights b).test K (fun _ => True) * scale b = total b K := by
  simp only [Weights.test,Weights.bit,if_true,one_mul,weights,div_eq_mul_inv]
  rw [← sum_mul,mul_assoc,inv_mul_cancel₀ (positive b).ne',mul_one]
  rfl

theorem norm : measure b (fun _ => True) = 1 := by
  have m := measure_lub b (fun _ => True)
  apply le_antisymm
  · apply m.2
    rintro _ ⟨K,_,rfl⟩
    apply le_of_mul_le_mul_right _ (positive b)
    rw [sum_scale,one_mul]
    exact (least b).1 (Set.mem_range_self _)
  · apply le_of_mul_le_mul_right _ (positive b)
    rw [one_mul]
    apply (least b).2
    rintro _ ⟨K,rfl⟩
    obtain ⟨N,cut⟩ := cutoff (b^2)
    have large : b^2 ≤ ((K+N : ℕ) : F) := cut.trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
    refine le_trans (increasing b (Nat.le_add_right K N)) ?_
    rw [← sum_scale]
    exact mul_le_mul_of_nonneg_right (m.1 ⟨K+N,large,rfl⟩) (positive b).le

/-- The normalized law is constructed at every positive parameter. -/
def distribution (h : 0 < b) : Distribution b where
  toWeights := weights b
  positive := h
  prob := measure b
  norm := norm b
  series := measure_lub b

theorem exists_distribution (h : 0 < b) : Nonempty (Distribution b) :=
  ⟨distribution b h⟩

end Complete
end Series

namespace Distribution
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {b : F} (P Q : Distribution b)

theorem weights_mono (h : P.w 0 ≤ Q.w 0) (i : ℕ) : P.w i ≤ Q.w i := by
  induction i with
  | zero => exact h
  | succ n ih =>
    apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
    rw [P.step,Q.step]
    exact mul_le_mul_of_nonneg_left ih (sq_nonneg _)

theorem initial_le : P.w 0 ≤ Q.w 0 := by
  by_contra! h
  have l : Q.prob (fun _ => True) ≤ 1 - (P.w 0 - Q.w 0) := by
    apply (Q.series (fun _ => True)).2
    rintro _ ⟨K,cut,rfl⟩
    have pos := lt_of_lt_of_le (pow_pos P.positive _) cut
    cases K with
    | zero =>
      rw [Nat.cast_zero] at pos
      exact False.elim (lt_irrefl _ pos)
    | succ n =>
      have m : ∑ i ∈ range n, Q.w (i+1) ≤ ∑ i ∈ range n, P.w (i+1) :=
        sum_le_sum (fun i _ => Q.weights_mono P h.le (i+1))
      have t := P.total (n+1)
      rw [sum_range_succ'] at t
      simp only [Weights.test,Weights.bit,if_true,one_mul]
      rw [sum_range_succ']
      linarith only [m,t]
  rw [Q.norm] at l
  linarith only [l,h]

/-- Even over an ordered field without a supplied completeness instance,
    two normalized models satisfying the recurrence must agree. -/
theorem unique : P = Q := by
  have e : P.w = Q.w := funext fun i =>
    le_antisymm (P.weights_mono Q (P.initial_le Q) i) (Q.weights_mono P (Q.initial_le P) i)
  have u : P.toWeights = Q.toWeights := by
    cases P with
    | mk p _ _ _ _ =>
      cases Q with
      | mk q _ _ _ _ =>
        cases p
        cases q
        simp_all only [Weights.mk.injEq]
  have m : P.prob = Q.prob := by
    funext A
    have s := P.series A
    rw [u] at s
    exact s.unique (Q.series A)
  cases P
  cases Q
  simp_all only [Distribution.mk.injEq, and_self]

end Distribution

namespace Series
variable {F : Type*} [Field F] [ConditionallyCompleteLinearOrder F] [IsStrictOrderedRing F]

theorem canonical (b : F) (h : 0 < b) (P : Distribution b) :
    P = distribution b h := P.unique _

omit [ConditionallyCompleteLinearOrder F] [IsStrictOrderedRing F] in
/-- The elementary terms are those of the exponential series. -/
theorem term_factorial (b : F) (i : ℕ) :
    term b i = (b^2)^i / (i.factorial : F) := by
  induction i with
  | zero => simp [term]
  | succ i ih =>
    rw [term,ih,← mul_div_assoc,div_div,Nat.factorial_succ,Nat.cast_mul,
      Nat.cast_add,Nat.cast_one,pow_succ' (b^2) i,mul_comm (i.factorial : F)]

omit [IsStrictOrderedRing F] in
theorem scale_factorial (b : F) :
    scale b = sSup (Set.range (fun K : ℕ => ∑ i ∈ range K, (b^2)^i / (i.factorial : F))) := by
  apply congrArg (fun g : ℕ → F => sSup (Set.range g))
  funext K
  simp only [total,term_factorial]

/-- The probability of one count equals its normalized factorial weight. -/
theorem atom (b : F) (P : Distribution b) (i : ℕ) :
    P.prob (fun j => j = i) = ((b^2)^i / (i.factorial : F)) / scale b := by
  have point : P.prob (fun j => j = i) = P.w i := by
    have h := P.series (fun j => j = i)
    have atLarge (K : ℕ) (gt : i < K) : P.test K (fun j => j = i) = P.w i := by
      unfold Weights.test
      rw [sum_eq_single_of_mem i (mem_range.mpr gt)]
      · simp [Weights.bit]
      · intro j _ ne
        simp [Weights.bit,ne]
    apply le_antisymm
    · apply h.2
      rintro _ ⟨K,_,rfl⟩
      by_cases gt : i < K
      · exact (atLarge K gt).le
      · have zero : P.test K (fun j => j = i) = 0 := by
          apply sum_eq_zero
          intro j hj
          have ne : j ≠ i := fun eq => gt (eq ▸ mem_range.mp hj)
          simp [Weights.bit,ne]
        rw [zero]
        exact P.nonneg _
    · obtain ⟨N,cut⟩ := cutoff (b^2)
      have far : b^2 ≤ ((N+(i+1) : ℕ) : F) :=
        cut.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
      exact h.1 ⟨_,far,(atLarge _ (by omega)).symm⟩
  have val := canonical b P.positive P
  rw [point]
  have e := congrArg (fun Q : Distribution b => Q.w i) val
  exact e.trans (congrArg (fun t => t / scale b) (term_factorial b i))

end Series
end Selmer.Line.Poisson

#print axioms Selmer.Line.Poisson.Series.norm
#print axioms Selmer.Line.Poisson.Series.exists_distribution
#print axioms Selmer.Line.Poisson.Distribution.unique
#print axioms Selmer.Line.Poisson.Series.canonical

#print axioms Selmer.Line.Poisson.Series.scale_factorial
#print axioms Selmer.Line.Poisson.Series.atom
