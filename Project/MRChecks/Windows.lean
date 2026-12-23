import MRChecks.Blocks
import Mathlib.Basic.Real.Basic

/-!
# The precision can grow arbitrarily fast with the lower end of a gap

The finite list at a sample need only contain the distinct finite
elementary divisor lengths. Free factors obstruct no window.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Windows
open Finset

def free (A : Finset ℕ) (lo hi : ℕ) := ∀ t ∈ A, t ≤ lo ∨ hi ≤ t

instance instFree (A : Finset ℕ) (lo hi : ℕ) : Decidable (free A lo hi) := by
  unfold free
  infer_instance

/-- The intervals may leave gaps but they cannot overlap. -/
theorem many (A : Finset ℕ) (d : ℕ) (bound : #A ≤ d)
    (lo hi : ℕ → ℕ) (step : ∀ i j, i < j → hi i ≤ lo j) :
    d+1 ≤ #((range (2*(d+1))).filter (fun i => free A (lo i) (hi i))) := by
  let I := range (2*(d+1))
  let fail := I.filter (fun i => ¬ free A (lo i) (hi i))
  have ex : ∀ i ∈ fail, ∃ t ∈ A, lo i < t ∧ t < hi i := by
    intro i h
    have z := (mem_filter.mp h).2
    unfold free at z
    push Not at z
    exact z
  choose! f hf using ex
  have few : #fail ≤ #A := by
    apply card_le_card_of_injOn f (fun i h => (hf i h).1)
    intro i u j v eq
    have a := (hf i u).2
    have b := (hf j v).2
    rcases lt_trichotomy i j with h|h|h
    · have := step i j h; omega
    · exact h
    · have := step j i h; omega
  have card := card_filter_add_card_filter_not (s := I)
    (fun i => free A (lo i) (hi i))
  change #_ + #fail = #I at card
  have n : #I = 2*(d+1) := card_range _
  change d+1 ≤ #(I.filter _)
  omega

/-- The initial scale exceeds the lower precision cost even when the
subsequent scales are specified before choosing the gap. -/
def start (colors l b : ℕ) := 8*(colors+b+l+6)

def width (colors l M b : ℕ) := start colors l b * 16^M + 2

def upper (colors l M b : ℕ) := width colors l M b + l + 2

def schedule (colors l M b : ℕ) :
    Blocks.Schedule (width colors l M b) M colors :=
  Blocks.geometric M colors (start colors l b) (by unfold start; omega)

theorem enough (colors l M b i : ℕ) :
    b + l + 4 ≤ (schedule colors l M b).n i := by
  have big : b + l + 4 ≤ start colors l b := by unfold start; omega
  exact big.trans (Nat.le_mul_of_pos_right (start colors l b) (by positivity : 0 < 16^i))

theorem larger (colors l M b : ℕ) : b < upper colors l M b := by
  have a := Nat.le_mul_of_pos_right (start colors l b) (by positivity : 0 < 16^M)
  unfold upper width
  unfold start at *
  omega

def cut (colors l M : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => upper colors l M (cut colors l M n)

theorem separated (colors l M : ℕ) :
    ∀ i j, i < j → upper colors l M (cut colors l M i) ≤ cut colors l M j := by
  have mono : StrictMono (cut colors l M) :=
    strictMono_nat_of_lt_succ fun i => larger colors l M (cut colors l M i)
  exact fun i j lt => mono.monotone (Nat.succ_le_of_lt lt)

structure Slice (d : ℕ) where
  Ω : Type
  [finite : Fintype Ω]
  weight : Ω → ℝ
  pos : ∀ x, 0 ≤ weight x
  lengths : Ω → Finset ℕ
  bound : ∀ x, #(lengths x) ≤ d

attribute [instance] Slice.finite
variable {d : ℕ} (s : Slice d)

def mass := ∑ x, s.weight x

def kept (lo hi : ℕ) := ∑ x, if free (s.lengths x) lo hi then s.weight x else 0

theorem nonneg : 0 ≤ mass s := sum_nonneg fun x _ => s.pos x

theorem coverage (lo hi : ℕ → ℕ) (step : ∀ i j, i < j → hi i ≤ lo j) :
    ((d:ℝ)+1) * mass s ≤ ∑ i ∈ range (2*(d+1)), kept s (lo i) (hi i) := by
  unfold mass kept
  rw [Finset.sum_comm (s := range _),Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (s.pos x)
  exact_mod_cast many (s.lengths x) d (s.bound x) lo hi step

theorem small (lo hi : ℕ → ℕ) (step : ∀ i j, i < j → hi i ≤ lo j)
    (a : ℝ) (each : ∀ i ∈ range (2*(d+1)), kept s (lo i) (hi i) < a) :
    mass s < a + a := by
  have lt := (coverage s lo hi step).trans_lt
    (Finset.sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) each)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at lt
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (d:ℝ)+1)
  linarith

end MRChecks.Windows
#print axioms MRChecks.Windows.small
