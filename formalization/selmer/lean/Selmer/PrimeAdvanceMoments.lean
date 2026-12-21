import Selmer.PrimeAdvanceCount

/-!
# Selection of eligible rational primes

The second moment for a finite set of eligible conductor primes is
derived from the summatory function at shortened lengths. The estimate
is useful both for a large fixed mean and for a growing mean. The
diagonal is charged only once.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Conductors
open Finset Support
open scoped Classical

variable {w : ℕ → ℕ} {P I a : Finset ℕ} {good : ℕ → Prop} {N : ℕ} {C H δ : ℚ}

def rate (w : ℕ → ℕ) (p : ℕ) := (w p : ℚ) / p

def mean (w : ℕ → ℕ) (I : Finset ℕ) := ∑ p ∈ I, rate w p

def mark (p : ℕ) (s : Finset ℕ) : ℚ := if p ∈ s then 1 else 0

def score (I s : Finset ℕ) : ℚ := ∑ p ∈ I, mark p s

def sumOn (w : ℕ → ℕ) (P : Finset ℕ) (N : ℕ) (f : Finset ℕ → ℚ) : ℚ :=
  ∑ s ∈ supports P N, (wt w s : ℚ) * f s

/-- Only cumulative counts and finite prime weights enter the error
input. There are no probabilistic independence assumptions. -/
def Regular (w : ℕ → ℕ) (P I : Finset ℕ) (N : ℕ) (C δ : ℚ) : Prop :=
  ∀ a ⊆ I, a.card ≤ 2 → ∃ e : ℚ,
    |(count w P (N / rad a) : ℚ) * rad a - count w P N| ≤ e * count w P N ∧
    e + C * mean w a ≤ δ

theorem rate_nonneg (w : ℕ → ℕ) (p : ℕ) : 0 ≤ rate w p :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem mean_nonneg (w : ℕ → ℕ) (I : Finset ℕ) : 0 ≤ mean w I :=
  sum_nonneg (fun p _ => rate_nonneg w p)

theorem one (w : ℕ → ℕ) (P : Finset ℕ) (N p : ℕ) :
    sumOn w P N (mark p) = through w P N {p} := by
  simp only [sumOn,through,sum_filter,mark,singleton_subset_iff,mul_ite,mul_one,mul_zero,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]

theorem two (w : ℕ → ℕ) (P : Finset ℕ) (N p q : ℕ) :
    sumOn w P N (fun s => mark p s * mark q s) = through w P N {p,q} := by
  simp only [sumOn,through,sum_filter,mark,insert_subset_iff,singleton_subset_iff,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  apply sum_congr rfl
  intro s _
  by_cases hp : p ∈ s <;> by_cases hq : q ∈ s <;> simp [hp,hq]

theorem limits (growth : Growth w P N C H) (reg : Regular w P I N C δ)
    (valid : Admissible good I) (sub : I ⊆ P) (inside : a ⊆ I) (small : a.card ≤ 2) :
    (1 - δ) * count w P N * ((wt w a : ℚ) / rad a) ≤ through w P N a ∧
    (through w P N a : ℚ) ≤ (1 + δ) * count w P N * ((wt w a : ℚ) / rad a) := by
  obtain ⟨e,he,hδ⟩ := reg _ inside small
  have ha := valid.subset inside
  have h := growth.joint ha (inside.trans sub) he
  unfold mean rate at hδ
  have hb := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have hpos : 0 < (rad a : ℚ) := Nat.cast_pos.mpr ha.pos
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hpos, le_div_iff₀ hpos]
  exact ⟨by linarith only [(abs_le.mp hb).1], by linarith only [(abs_le.mp hb).2]⟩

theorem first_moment (growth : Growth w P N C H) (reg : Regular w P I N C δ)
    (valid : Admissible good I) (sub : I ⊆ P) :
    (1 - δ) * count w P N * mean w I ≤ sumOn w P N (score I) := by
  simp only [sumOn,score,mean,mul_sum]
  rw [sum_comm (s := supports P N)]
  apply sum_le_sum
  intro p hp
  change _ ≤ sumOn w P N (mark p)
  rw [one]
  simpa only [wt,rad,rate,prod_singleton] using (limits growth reg valid sub
    (singleton_subset_iff.mpr hp) (by simp)).1

theorem second_moment (growth : Growth w P N C H) (reg : Regular w P I N C δ)
    (valid : Admissible good I) (sub : I ⊆ P) (hδ : 0 ≤ δ) :
    sumOn w P N (fun s => score I s ^ 2) ≤
      (1 + δ) * count w P N * (mean w I + mean w I ^ 2) := by
  let Z := (1 + δ) * count w P N
  have hz : 0 ≤ Z := mul_nonneg (add_nonneg zero_le_one hδ) (Nat.cast_nonneg _)
  have h (p q : ℕ) (hp : p ∈ I) (hq : q ∈ I) :
      sumOn w P N (fun s => mark p s * mark q s) ≤
        Z * ((if q = p then rate w p else 0) + rate w p * rate w q) := by
    rw [two]
    by_cases he : p = q
    · subst q
      rw [if_pos rfl,insert_eq_of_mem (mem_singleton_self _)]
      have bound : (through w P N {p} : ℚ) ≤ Z * rate w p := by
        simpa only [Z,wt,rad,rate,prod_singleton] using (limits growth reg valid sub
          (singleton_subset_iff.mpr hp) (by simp)).2
      exact bound.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_self_nonneg _)) hz)
    · rw [if_neg (Ne.symm he),zero_add]
      have hpq : {p,q} ⊆ I := insert_subset_iff.mpr ⟨hp,singleton_subset_iff.mpr hq⟩
      simpa only [Z,wt,rad,prod_insert (not_mem_singleton.mpr he),prod_singleton,
        rate,Nat.cast_mul,div_mul_div_comm] using (limits growth reg valid sub hpq
          (by rw [card_pair he])).2
  have eq : sumOn w P N (fun s => score I s ^ 2) =
      ∑ p ∈ I, ∑ q ∈ I, sumOn w P N (fun s => mark p s * mark q s) := by
    simp only [sumOn,score,sq,sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm (s := supports P N)]
    exact sum_congr rfl (fun _ _ => sum_comm)
  rw [eq]
  refine le_trans (sum_le_sum (fun p hp => sum_le_sum (fun q hq => h p q hp hq))) ?_
  simp only [← mul_sum,sum_add_distrib,sum_ite_eq',ite_mul,zero_mul]
  apply le_of_eq
  rw [show (∑ p ∈ I, if p ∈ I then rate w p else 0) = mean w I by
    exact sum_congr rfl (fun _ hp => if_pos hp)]
  unfold mean
  rw [← sum_mul,sq]


/-- Chebyshev around the reciprocal-prime main term. For a shortage of
k eligible primes use h = mean w I - k, when this difference is positive. -/
theorem concentration (growth : Growth w P N C H) (reg : Regular w P I N C δ)
    (valid : Admissible good I) (sub : I ⊆ P) (hδ : 0 ≤ δ)
    {h : ℚ} (hh : 0 ≤ h) :
    sumOn w P N (fun s => if h ≤ |score I s - mean w I| then 1 else 0) * h^2 ≤
      count w P N * ((1 + δ) * mean w I + 3 * δ * mean w I ^ 2) := by
  have cheb : sumOn w P N (fun s => if h ≤ |score I s - mean w I| then 1 else 0) * h^2 ≤
      sumOn w P N (fun s => (score I s - mean w I)^2) := by
    unfold sumOn
    rw [sum_mul]
    apply sum_le_sum
    intro s _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    dsimp only
    split
    · rename_i hx
      rw [one_mul]
      rcases le_total 0 (score I s - mean w I) with hn|hn
      · rw [abs_of_nonneg hn] at hx
        exact pow_le_pow_left₀ hh hx 2
      · rw [abs_of_nonpos hn] at hx
        have hsq := pow_le_pow_left₀ hh hx 2
        simp only [sq,neg_mul_neg] at hsq ⊢
        exact hsq
    · rw [zero_mul]
      exact sq_nonneg _
  have eq : sumOn w P N (fun s => (score I s - mean w I)^2) =
      sumOn w P N (fun s => score I s^2) - sumOn w P N (score I) * (2 * mean w I) +
        count w P N * mean w I ^ 2 := by
    unfold sumOn count
    rw [Nat.cast_sum,sum_mul,sum_mul,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  apply cheb.trans
  rw [eq]
  have h₁ := mul_le_mul_of_nonneg_right (first_moment growth reg valid sub)
    (mul_nonneg (by norm_num : (0:ℚ) ≤ 2) (mean_nonneg w I))
  have h₂ := second_moment growth reg valid sub hδ
  linarith only [h₁,h₂]

/-- Take the edge set to be the pairs of distinct rational primes
in common intervals. The pair sum is not a hypothesis about divisors. -/
theorem collision (growth : Growth w P N C H) (E : Finset (ℕ × ℕ))
    (valid : ∀ e ∈ E, Prime e.1 ∧ Prime e.2 ∧ e.1 ≠ e.2) :
    sumOn w P N (fun s => if ∃ e ∈ E, e.1 ∈ s ∧ e.2 ∈ s then 1 else 0) ≤
      C * count w P N * ∑ e ∈ E, rate w e.1 * rate w e.2 := by
  apply le_trans (b := ∑ e ∈ E, sumOn w P N (fun s => mark e.1 s * mark e.2 s))
  · unfold sumOn
    rw [sum_comm (s := E)]
    apply sum_le_sum
    intro s _
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have nn (e : ℕ × ℕ) (_ : e ∈ E) : 0 ≤ mark e.1 s * mark e.2 s := by
      unfold mark
      split_ifs <;> norm_num
    dsimp only
    split
    · rename_i he
      obtain ⟨e,he,ha,hb⟩ := he
      simpa only [mark,if_pos ha,if_pos hb,mul_one] using single_le_sum nn he
    · exact sum_nonneg nn
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  obtain ⟨hp,hq,ne⟩ := valid e he
  have hpos : 0 < rad {e.1,e.2} := by
    rw [rad,prod_insert (not_mem_singleton.mpr ne),prod_singleton]
    exact Nat.mul_pos (Nat.pos_of_ne_zero hp.ne_zero) (Nat.pos_of_ne_zero hq.ne_zero)
  rw [two]
  have h := (le_div_iff₀ (Nat.cast_pos.mpr hpos : (0:ℚ) < rad {e.1,e.2})).mpr
    (growth.divisor hpos)
  rw [rate,rate,div_mul_div_comm,← mul_div_assoc]
  simpa only [wt,rad,rate,prod_insert (not_mem_singleton.mpr ne),prod_singleton,
    Nat.cast_mul] using h

#print axioms Selmer.Conductors.concentration
#print axioms Selmer.Conductors.collision


theorem score_eq (I s : Finset ℕ) : score I s = (↑(I ∩ s).card : ℚ) := by
  have eq : I.filter (· ∈ s) = I ∩ s := by ext p; simp
  simp only [score,mark,sum_boole,eq]

/-- The upper-endpoint cut loses at most the outer shell of the
summatory count. The replacement need only be controlled on supports
that have passed all earlier cuts. -/
theorem boundary {n : ℕ} (hn : n ≤ N) (retained : Finset ℕ → Prop)
    (height : Finset ℕ → ℚ) {ratio : ℚ} (pos : 0 ≤ ratio)
    (fits : n * ratio ≤ N)
    (bound : ∀ s ∈ supports P N, retained s → height s ≤ rad s * ratio) :
    sumOn w P N (fun s => if retained s ∧ (N : ℚ) < height s then 1 else 0) ≤
      (count w P N : ℚ) - count w P n := by
  have sub : supports P n ⊆ supports P N := fun s hs => by
    obtain ⟨h₁,h₂⟩ := mem_supports.mp hs
    exact mem_supports.mpr ⟨h₁,h₂.trans hn⟩
  unfold sumOn count
  rw [Nat.cast_sum,Nat.cast_sum,← sum_sdiff_eq_sub sub,← sum_filter_of_ne (p := fun s => s ∉ supports P n)]
  · have he : (supports P N).filter (fun s => s ∉ supports P n) =
        supports P N \ supports P n := by ext s; simp
    rw [he]
    apply sum_le_sum
    intro s _
    dsimp only
    split
    · rw [mul_one]
    · rw [mul_zero]; exact Nat.cast_nonneg _
  · intro s hs he
    by_contra h
    have hh : rad s ≤ n := (mem_supports.mp h).2
    have he' : ¬ (retained s ∧ (N : ℚ) < height s) := fun hx =>
      not_le.mpr hx.2 ((bound s hs hx.1).trans
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) pos).trans fits))
    exact he (by simp [he'])

#print axioms Selmer.Conductors.boundary

end Selmer.Conductors
#print axioms Selmer.Conductors.first_moment
#print axioms Selmer.Conductors.second_moment
