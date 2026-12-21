import Selmer.PrimeSelection

/-!
# One sign test controls all the class tests

The empirical law assigns zero score at omitted primes. Its mass on
the labels can be less than one. Work with the full sum of absolute
differences, without dividing by two.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Discrepancy
open scoped Classical
open Sampling Selection Selection.Model Fintype

variable {G M A B : Type*} {p k : ℕ}
  [Group G] [Group M] [Fintype G] [Fintype A] [Fintype B] [DecidableEq B] [NeZero p]
  (L : Model G M A B p k) (a : Vec B p k) (W : A → Prop)

/-- Expand each ratio in its label frequencies including the missing mass. -/
theorem expand (μ ν : G → ℚ) (f : A → ℚ) :
    L.frac μ ν a W f =
      ∑ x, L.frac μ ν a W (hit (fun z => z = x)) * f x := by
  unfold frac Tests.sumOn mass
  simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
  apply Fintype.sum_congr
  intro g
  by_cases h : L.tests.code g = a
  · by_cases hw : W (L.tests.label g)
    · simp [Tests.draw, h, restrict, hw, hit, mul_ite, ite_mul]
      ring
    · simp [Tests.draw, h, restrict, hw]
  · simp [Tests.draw, h]

def gap (μ ν : G → ℚ) (x : A) :=
  L.frac μ ν a W (hit (fun z => z = x)) -
    L.frac (uniform G) (uniform G) a W (hit (fun z => z = x))

def sgn (z : ℚ) : ℚ := if 0 ≤ z then 1 else -1

theorem sign_eq (z : ℚ) : z * sgn z = |z| := by
  by_cases hz : 0 ≤ z
  · simp [sgn, hz, abs_of_nonneg hz]
  · simp [sgn, hz, abs_of_neg (lt_of_not_ge hz)]


theorem sgn_bounded (z : ℚ) : |sgn z| ≤ 1 := by
  unfold sgn
  split <;> apply abs_le.mpr <;> constructor <;> norm_num

theorem witness (μ ν : G → ℚ) :
    let f := fun x => sgn (gap L a W μ ν x)
    |L.frac μ ν a W f - L.frac (uniform G) (uniform G) a W f| =
      ∑ x, |gap L a W μ ν x| := by
  intro f
  rw [expand L a W μ ν, expand L a W (uniform G) (uniform G), ← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  change |∑ x, gap L a W μ ν x * sgn (gap L a W μ ν x)| = _
  simp only [sign_eq]
  exact abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)

variable {Y : Type*} [Fintype Y]
open Marked

def delta (g : Y → G) (live : Y → Prop) (x : A) :=
  Exposure.uniform (fun y : Cell L g a W => value L g live (hit (fun z => z = x)) y.val) -
    L.frac (uniform G) (uniform G) a W (hit (fun z => z = x))

/-- In particular this applies to the uniform bound in prime_selection. -/
theorem all_labels (g : Y → G) (live : Y → Prop) {T ε : ℚ}
    (h : ∀ f : A → ℚ, (∀ x, |f x| ≤ 1) →
      T^2 * |Exposure.uniform (fun y : Cell L g a W => value L g live f y.val) -
          L.frac (uniform G) (uniform G) a W f| < ε) :
    T^2 * (∑ x, |delta L a W g live x|) < ε := by
  let μ := push 1 g live
  let ν := push 1 g (fun _ => True)
  have hd : delta L a W g live = gap L a W μ ν := by
    funext x
    unfold gap delta μ ν
    rw [cell_mean L g live zero_lt_one]
  rw [hd, ← witness L a W μ ν]
  rw [cell_mean L g live zero_lt_one]
  exact h _ (fun _ => sgn_bounded _)

end Selmer.Discrepancy
#print axioms Selmer.Discrepancy.witness
#print axioms Selmer.Discrepancy.all_labels

