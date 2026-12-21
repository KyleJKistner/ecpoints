import Bridge.Stationary
import Bridge.PairTests

/-!
# Comparing a full finite history with the parity law

Stop before the first exceptional exposure. On a stopped path we use the
actual terminal test from that point onward, so its error is charged once.
Steps may have any preassigned widths, including zero. The comparison
needs only the conditional test of the next height.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ECPoints.Path
open Selmer.WidthTwo Selmer.Support ECPoints.Mixing
open scoped Classical

variable {Ω H : Type*} {p : ℚ} (hp : 2 ≤ p)
    {μ : Ω → ℚ} (pos : ∀ ω, 0 ≤ μ ω)

/-- A partition cell can be past the stopping time, the first cell
at which the process stops, or an exposure with a tested transition. -/
def Cell (μ : Ω → ℚ) (p ε : ℚ) (w : ℕ) (s : Finset Ω) (before after : Ω → Prop)
    (old new : Ω → ℕ) : Prop :=
  (∀ ω ∈ s, ¬ before ω ∧ ¬ after ω) ∨
  (∀ ω ∈ s, before ω ∧ ¬ after ω) ∨
  (∀ ω ∈ s, before ω ∧ after ω) ∧
    ∀ g : ℕ → ℚ, (∀ n, 0 ≤ g n ∧ g n ≤ 1) →
      |∑ ω ∈ s, μ ω * (g (new ω) - (P p)^[w] g (old ω))| ≤ ε * ∑ ω ∈ s, μ ω

def loss (μ : Ω → ℚ) (alive : Ω → Prop) (ω : Ω) : ℚ := if alive ω then 0 else μ ω

def test (alive : Ω → Prop) (height : Ω → ℕ) (actual : Ω → ℚ) (g : ℕ → ℚ) (ω : Ω) :=
  if alive ω then g (height ω) else actual ω

include hp pos in
theorem local_error {ε : ℚ} (he : 0 ≤ ε) {w : ℕ} {s : Finset Ω}
    {before after : Ω → Prop} {old new : Ω → ℕ} (ok : Cell μ p ε w s before after old new)
    {actual : Ω → ℚ} (ha : ∀ ω, 0 ≤ actual ω ∧ actual ω ≤ 1)
    {g : ℕ → ℚ} (hg : ∀ n, 0 ≤ g n ∧ g n ≤ 1) :
    |∑ ω ∈ s, μ ω * (test after new actual g ω - test before old actual ((P p)^[w] g) ω)| ≤
      ε * (∑ ω ∈ s, μ ω) + ∑ ω ∈ s, (loss μ after ω - loss μ before ω) := by
  have hw := mul_nonneg he (Finset.sum_nonneg (s := s) fun ω _ => pos ω)
  rcases ok with dead | stop | ⟨go,hgo⟩
  · suffices (∀ ω ∈ s, test after new actual g ω = test before old actual ((P p)^[w] g) ω ∧
        loss μ after ω = loss μ before ω) by
      rw [Finset.sum_eq_zero (fun ω hω => by rw [(this ω hω).1,sub_self,mul_zero]),
        abs_zero,Finset.sum_eq_zero (f := fun ω => loss μ after ω - loss μ before ω)
          (fun ω hω => by rw [(this ω hω).2,sub_self]),add_zero]
      exact hw
    intro ω hω
    simp [test,loss,(dead ω hω).1,(dead ω hω).2]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply le_add_of_nonneg_of_le hw
    apply Finset.sum_le_sum
    intro ω hω
    simp only [test,loss,(stop ω hω).1,(stop ω hω).2,ite_true,ite_false,sub_zero,
      abs_mul,abs_of_nonneg (pos ω)]
    apply mul_le_of_le_one_right (pos ω)
    have hb := unit_interval (by linarith : 1 < p) hg w (old ω)
    rw [abs_le]
    constructor <;> linarith [(ha ω).1,(ha ω).2,hb.1,hb.2]
  · have hl : (∑ ω ∈ s, (loss μ after ω - loss μ before ω)) = 0 :=
      Finset.sum_eq_zero fun ω hω => by simp [loss,(go ω hω).1,(go ω hω).2]
    rw [hl,add_zero]
    apply le_trans _ (hgo g hg)
    apply le_of_eq
    congr 1
    apply Finset.sum_congr rfl
    intro ω hω
    simp [test,(go ω hω).1,(go ω hω).2]

variable [Fintype Ω] [Fintype H]
  (history : ℕ → Ω → H) (height : ℕ → Ω → ℕ) (alive : ℕ → Ω → Prop)
  (width left : ℕ → ℕ) (ε : ℕ → ℚ) (m : ℕ)
  (norm : ∑ ω, μ ω = 1) (he : ∀ i < m, 0 ≤ ε i)
  (ok : ∀ i < m, ∀ y, Cell μ p (ε i) (width i)
    (Finset.univ.filter (fun ω => history i ω = y))
    (alive i) (alive (i+1)) (height i) (height (i+1)))
  (count : ∀ i < m, left i = width i + left (i+1))
  {f : ℕ → ℚ} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)

def value (μ : Ω → ℚ) (height : ℕ → Ω → ℕ) (alive : ℕ → Ω → Prop)
    (p : ℚ) (left : ℕ → ℕ) (f : ℕ → ℚ) (i m : ℕ) : ℚ :=
  ∑ ω, μ ω * test (alive i) (height i) (f ∘ height m) ((P p)^[left i] f) ω

include hp pos norm he ok count hf

theorem one_step {i : ℕ} (hi : i < m) :
    |value μ height alive p left f (i+1) m - value μ height alive p left f i m| ≤
      ε i + ((∑ ω, loss μ (alive (i+1)) ω) - ∑ ω, loss μ (alive i) ω) := by
  have hu := unit_interval (by linarith : 1 < p) hf (left (i+1))
  have ha (ω : Ω) : 0 ≤ (f ∘ height m) ω ∧ (f ∘ height m) ω ≤ 1 := hf _
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun y _ => local_error hp pos (he i hi) (ok i hi y) ha hu)
  have ht := (Finset.abs_sum_le_sum_abs _ _).trans hs
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_fiberwise _ (history i),
    Finset.sum_fiberwise _ (history i),Finset.sum_fiberwise _ (history i),
    norm,mul_one,Finset.sum_sub_distrib] at ht
  unfold value
  rw [count i hi,Function.iterate_add_apply,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact ht

theorem telescope {j : ℕ} (hj : j ≤ m) :
    |value μ height alive p left f j m - value μ height alive p left f 0 m| ≤
      (∑ i ∈ Finset.range j, ε i) +
      ((∑ ω, loss μ (alive j) ω) - ∑ ω, loss μ (alive 0) ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs := one_step hp pos history height alive width left ε m norm he ok count hf hj
    apply (abs_sub_le _ (value μ height alive p left f j m) _).trans
    rw [Finset.sum_range_succ]
    linarith only [hs,ih (by omega)]

variable {h : ℕ} (on : ∀ ω, alive 0 ω) (initial : ∀ ω, height 0 ω = h) (last : left m = 0)
include on initial last

theorem compare :
    |(∑ ω, μ ω * f (height m ω)) - (P p)^[left 0] f h| ≤
      (∑ i ∈ Finset.range m, ε i) + mass μ (fun ω => ¬ alive m ω) := by
  have hv : value μ height alive p left f m m = ∑ ω, μ ω * f (height m ω) := by
    simp [value,last,test]
  have hs : value μ height alive p left f 0 m = (P p)^[left 0] f h := by
    simp only [value,test,on,ite_true,initial,← Finset.sum_mul,norm,one_mul]
  have ht := telescope hp pos history height alive width left ε m norm he ok count hf le_rfl
  rw [hv,hs] at ht
  have hd : mass μ (fun ω => ¬ alive m ω) = ∑ ω, loss μ (alive m) ω := by
    apply Finset.sum_congr rfl
    intro ω _
    by_cases a : alive m ω <;> simp [a,loss]
  rw [hd]
  simpa [loss,on] using ht

/-- One bound for the entire history. It separates transition errors,
exceptional mass and the parity-conditioned limiting error. -/
theorem residual_law :
    let N := left 0
    let q := (p : ℝ)
    |((∑ ω, μ ω * f (height m ω) : ℚ) : ℝ) - law q (h+N) f| ≤
      ((∑ i ∈ Finset.range m, ε i) + mass μ (fun ω => ¬ alive m ω) : ℚ) +
      (q^h+q+1)/((q^2-1)*q^N) := by
  have ht := compare hp pos history height alive width left ε m norm he ok count hf on initial last
  apply (abs_sub_le _ ((P p)^[left 0] f h : ℝ) _).trans
  exact add_le_add (by exact_mod_cast ht) (convergence hf hp h (left 0))

end ECPoints.Path
#print axioms ECPoints.Path.residual_law
