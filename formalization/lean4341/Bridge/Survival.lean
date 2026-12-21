import Bridge.OneClass

/-!
# Stopping before exceptional histories

All weights are taken on the original sample space. A cell may be killed
in full, or exposed under the single-class bound of OneClass. On a good
cell we still allow extra killing after the label is learned.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ECPoints.OneClass
open Selmer.WidthTwo Selmer.Support Fintype
open scoped Classical

variable {k Ω H : Type*} [Field k] [Fintype k]

/-- A complete cell in the partition before an exposure. -/
def Valid (k : Type*) [Field k] [Fintype k] (μ : Ω → ℚ) (s : Finset Ω)
    (old new : Ω → ℕ) (before after : Ω → Prop) : Prop :=
  (∀ ω ∈ s, ¬ after ω) ∨
  ∃ (d : ℕ) (A : Ω → Fin d → k × k) (b c : Ω → k),
    (∀ ω ∈ s, before ω ∧ old ω = d) ∧ Single s μ A ∧
    (∀ ω ∈ s, after ω → new ω = nextHeight d (rk (A ω)) (c ω) (b ω))

/-- An upper bound on the new height suffices. -/
def Dominated (k : Type*) [Field k] [Fintype k] (μ : Ω → ℚ) (s : Finset Ω)
    (old new : Ω → ℕ) (before after : Ω → Prop) : Prop :=
  (∀ ω ∈ s, ¬ after ω) ∨
  ∃ (d : ℕ) (A : Ω → Fin d → k × k) (b c : Ω → k),
    (∀ ω ∈ s, before ω ∧ old ω = d) ∧ Single s μ A ∧
    (∀ ω ∈ s, after ω → new ω ≤ nextHeight d (rk (A ω)) (c ω) (b ω))

theorem Valid.dominated {s : Finset Ω} {μ : Ω → ℚ} {old new : Ω → ℕ} {before after : Ω → Prop}
    (h : Valid k μ s old new before after) : Dominated k μ s old new before after := by
  rcases h with h | ⟨d,A,b,c,prev,test,step⟩
  · exact .inl h
  · exact .inr ⟨d,A,b,c,prev,test,fun ω hω a => (step ω hω a).le⟩

def potential (μ : Ω → ℚ) (height : Ω → ℕ) (alive : Ω → Prop) (ω : Ω) : ℚ :=
  if alive ω then μ ω * 2^height ω else 0

variable {μ : Ω → ℚ} (hq : 3 ≤ (card k : ℚ)) (pos : ∀ ω, 0 ≤ μ ω)

include hq pos in
theorem cell_le {s : Finset Ω} {old new : Ω → ℕ} {before after : Ω → Prop}
    (ok : Dominated k μ s old new before after) :
    (∑ ω ∈ s, potential μ new after ω) ≤
      (1/3) * (∑ ω ∈ s, potential μ old before ω) + (11/3) * (∑ ω ∈ s, μ ω) := by
  rcases ok with dead | ⟨d,A,b,c,past,test,change⟩
  · apply le_trans (b := 0)
    · apply Finset.sum_nonpos
      intro ω hω
      simp [potential,dead ω hω]
    apply add_nonneg
    · apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg
      intro ω _
      unfold potential
      split
      · exact mul_nonneg (pos _) (by positivity)
      · exact le_rfl
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun ω _ => pos ω)
  · have hs := step s μ A hq (fun ω _ => pos ω) test b c
    rw [Fintype.card_fin] at hs
    have hp : (∑ ω ∈ s, potential μ old before ω) = (∑ ω ∈ s, μ ω) * 2^d := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ω hω
      simp [potential,(past ω hω).1,(past ω hω).2]
    rw [hp]
    refine le_trans ?_ (hs.trans (le_of_eq (by ring)))
    apply Finset.sum_le_sum
    intro ω hω
    unfold potential
    split
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (change ω hω ‹_›)) (pos _)
    · exact mul_nonneg (pos _) (by positivity)

include hq pos in
theorem cell {s : Finset Ω} {old new : Ω → ℕ} {before after : Ω → Prop}
    (ok : Valid k μ s old new before after) :
    (∑ ω ∈ s, potential μ new after ω) ≤
      (1/3) * (∑ ω ∈ s, potential μ old before ω) + (11/3) * (∑ ω ∈ s, μ ω) :=
  cell_le hq pos ok.dominated

section Bounds
variable [Fintype Ω] [Fintype H] (history : ℕ → Ω → H)
    (height : ℕ → Ω → ℕ) (alive : ℕ → Ω → Prop) (m r : ℕ)
    (start : ∀ ω, height 0 ω ≤ r)
    (ok : ∀ i < m, ∀ y, Dominated k μ (Finset.univ.filter (fun ω => history i ω = y))
      (height i) (height (i+1)) (alive i) (alive (i+1)))

include hq pos ok in
theorem exposure_le {i : ℕ} (hi : i < m) :
    (∑ ω, potential μ (height (i+1)) (alive (i+1)) ω) ≤
      (1/3) * (∑ ω, potential μ (height i) (alive i) ω) + (11/3) * (∑ ω, μ ω) := by
  have hi' := Finset.sum_le_sum (s := Finset.univ) fun y _ => cell_le hq pos (ok i hi y)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_fiberwise _ (history i),Finset.sum_fiberwise _ (history i),
    Finset.sum_fiberwise _ (history i)] at hi'
  exact hi'

include hq pos start ok in
theorem stopped_le {j : ℕ} (hj : j ≤ m) :
    (∑ ω, potential μ (height j) (alive j) ω) ≤
      ((1/3)^j * 2^r + 11/2) * (∑ ω, μ ω) := by
  induction j with
  | zero =>
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ω _
    unfold potential
    split
    · rw [mul_comm]
      apply mul_le_mul_of_nonneg_right _ (pos _)
      rw [pow_zero,one_mul]
      exact (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (start _)).trans (by linarith)
    · exact mul_nonneg (by positivity) (pos _)
  | succ j ih =>
    have he := exposure_le hq pos history height alive m ok hj
    rw [pow_succ]
    linarith only [he,ih (by omega)]

include hq pos start ok in
/-- No renormalization by survival is needed to control the actual tail.
The exceptional mass is charged once, at the end. -/
theorem tail_le {j : ℕ} (hj : j ≤ m) (burn : (2:ℚ)^r ≤ 3^j) (n : ℕ) :
    mass μ (fun ω => n ≤ height j ω) ≤
      mass μ (fun ω => ¬ alive j ω) + (13/2) * (∑ ω, μ ω) / 2^n := by
  have hw : 0 ≤ ∑ ω, μ ω := Finset.sum_nonneg fun ω _ => pos ω
  have ht : (1/3 : ℚ)^j * 2^r ≤ 1 := by
    rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),one_mul]
    exact burn
  have hs := stopped_le hq pos history height alive m r start ok hj
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  refine le_trans ?_ (hs.trans (mul_le_mul_of_nonneg_right (by linarith) hw))
  unfold mass
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ω _
  by_cases a : alive j ω
  · simp only [a,potential,not_true_eq_false,ite_false,sub_zero,ite_true]
    split
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ‹_›) (pos _)
    · rw [zero_mul]
      exact mul_nonneg (pos _) (by positivity)
  · simp only [a,potential,not_false_eq_true,ite_true,ite_false]
    split
    · simp
    · exact mul_nonpos_of_nonpos_of_nonneg (by simpa using neg_nonpos.mpr (pos ω)) (by positivity)

end Bounds

variable [Fintype Ω] [Fintype H] (history : ℕ → Ω → H)
    (height : ℕ → Ω → ℕ) (alive : ℕ → Ω → Prop) (m r : ℕ)
    (start : ∀ ω, height 0 ω ≤ r)
    (ok : ∀ i < m, ∀ y, Valid k μ (Finset.univ.filter (fun ω => history i ω = y))
      (height i) (height (i+1)) (alive i) (alive (i+1)))

include hq pos ok in
theorem exposure {i : ℕ} (hi : i < m) :
    (∑ ω, potential μ (height (i+1)) (alive (i+1)) ω) ≤
      (1/3) * (∑ ω, potential μ (height i) (alive i) ω) + (11/3) * (∑ ω, μ ω) :=
  exposure_le hq pos history height alive m (fun i hi y => (ok i hi y).dominated) hi

include hq pos start ok in
theorem stopped {j : ℕ} (hj : j ≤ m) :
    (∑ ω, potential μ (height j) (alive j) ω) ≤
      ((1/3)^j * 2^r + 11/2) * (∑ ω, μ ω) :=
  stopped_le hq pos history height alive m r start (fun i hi y => (ok i hi y).dominated) hj

include hq pos start ok in
/-- No renormalization by survival is needed to control the actual tail.
The exceptional mass is charged once, at the end. -/
theorem tail {j : ℕ} (hj : j ≤ m) (burn : r ≤ j) (n : ℕ) :
    mass μ (fun ω => n ≤ height j ω) ≤
      mass μ (fun ω => ¬ alive j ω) + (13/2) * (∑ ω, μ ω) / 2^n := by
  refine tail_le hq pos history height alive m r start (fun i hi y => (ok i hi y).dominated) hj ?_ n
  exact (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) burn).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) j)

end ECPoints.OneClass
#print axioms ECPoints.OneClass.stopped
#print axioms ECPoints.OneClass.tail
#print axioms ECPoints.OneClass.tail_le
