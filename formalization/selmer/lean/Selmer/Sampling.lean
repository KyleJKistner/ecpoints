import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# From bounded-degree class estimates to a conditional law

All estimates are rational and finite. The end point estimates may have
any rational upper bounds. We keep the interval mass unnormalized and
allow a different numerator and denominator measure, so the numerator
may assign zero at already exposed primes. No independence of the
evaluation coordinates is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Sampling

open scoped Classical
variable {G A C U Y : Type*}

def mass [Fintype G] (μ : G → ℚ) (f : G → ℚ) := ∑ g, μ g * f g

def atom [Fintype G] (μ : G → ℚ) (q : G → C) (c : C) :=
  ∑ g, if q g = c then μ g else 0

def restrict (test : G → Prop) (f : G → ℚ) (g : G) :=
  if test g then f g else 0

variable [Fintype G]

theorem grouped [Fintype C] (μ : G → ℚ) (q : G → C) (f : C → ℚ) :
    mass μ (fun g => f (q g)) = ∑ c, atom μ q c * f c := by
  simp only [atom, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [mass]

theorem bound_sum {ι : Type*} [Fintype ι] {f : ι → ℚ} {e : ℚ}
    (hf : ∀ i, |f i| ≤ e) :
    |∑ i, f i| ≤ (Fintype.card ι : ℚ) * e := by
  have h := fun i => abs_le.mp (hf i)
  apply abs_le.mpr
  constructor
  · simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1))
  · simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2))

theorem abs_product (x y : ℚ) : |x*y| = |x| * |y| := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (mul_nonneg hx hy)]
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx hy), mul_neg]
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx hy), neg_mul]
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hx hy), neg_mul_neg]

theorem bounded_test [Fintype C] {μ ν : G → ℚ} {q : G → C} {e : ℚ}
    (he : ∀ c, |atom μ q c - atom ν q c| ≤ e)
    (f : C → ℚ) (hf : ∀ c, |f c| ≤ 1) :
    |mass μ (fun g => f (q g)) - mass ν (fun g => f (q g))|
        ≤ (Fintype.card C : ℚ) * e := by
  rw [grouped, grouped, ← Finset.sum_sub_distrib]
  apply bound_sum
  intro c
  rw [← sub_mul, abs_product]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf c)).trans (he c)

/-- q u is the label of a conjugacy class in the extension recording the
test field and a single scalar reading. read and kernel live on its small
label set. δ is the exact identity of signed probes at a prescribed vector. -/
structure Tests (G A C U Y : Type*) [Fintype U] where
  label : G → A
  code : G → Y
  q : U → G → C
  read : U → C → A
  kernel : U → C → Y → ℚ
  factor : ∀ u g, read u (q u g) = label g
  bounded : ∀ u c a, |kernel u c a| ≤ 1
  δ : ∀ g a, ∑ u, kernel u (q u g) a =
    if code g = a then (Fintype.card U : ℚ) else 0


namespace Tests
variable [Fintype U] (T : Tests G A C U Y)

def draw (a : Y) (f : A → ℚ) (g : G) :=
  if T.code g = a then f (T.label g) else 0

def test (u : U) (a : Y) (f : A → ℚ) (c : C) := T.kernel u c a * f (T.read u c)

theorem collapse (μ : G → ℚ) (a : Y) (f : A → ℚ) :
    ∑ u, mass μ (fun g => T.test u a f (T.q u g)) =
      (Fintype.card U : ℚ) * mass μ (T.draw a f) := by
  simp only [mass, test, T.factor]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro g _
  rw [← Finset.mul_sum, ← Finset.sum_mul, T.δ]
  by_cases h : T.code g = a <;> simp [draw, h, mul_left_comm]

variable [Fintype C] [Nonempty U]

theorem estimate {μ ν : G → ℚ} {e : ℚ}
    (he : ∀ u c, |atom μ (T.q u) c - atom ν (T.q u) c| ≤ e)
    (a : Y) (f : A → ℚ) (hf : ∀ l, |f l| ≤ 1) :
    |mass μ (T.draw a f) - mass ν (T.draw a f)| ≤ (Fintype.card C : ℚ) * e := by
  have hU : 0 < (Fintype.card U : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ hU
  rw [← abs_of_pos hU, ← abs_product, abs_of_pos hU, mul_sub, ← T.collapse,
    ← T.collapse, ← Finset.sum_sub_distrib]
  apply bound_sum
  intro u
  apply bounded_test (he u) (T.test u a f)
  intro c
  unfold test
  rw [abs_product]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans (T.bounded u c a)

end Tests


/-- Interval subtraction with two endpoint remainders and a budget for
deletions or changes of labels, all in raw count units. -/
structure Endpoints (m v n₁ n₀ r₁ r₀ loss : ℚ) : Prop where
  pos : n₀ < n₁
  data : ∃ a₁ a₀ : ℚ, |a₁ - n₁*v| ≤ r₁ ∧ |a₀ - n₀*v| ≤ r₀ ∧
    |(n₁-n₀)*m - (a₁-a₀)| ≤ loss

theorem Endpoints.bound {m v n₁ n₀ r₁ r₀ loss : ℚ}
    (h : Endpoints m v n₁ n₀ r₁ r₀ loss) :
    |m - v| ≤ (r₁ + r₀ + loss)/(n₁ - n₀) := by
  obtain ⟨hp, a₁, a₀, h₁, h₀, hl⟩ := h
  have hp' := sub_pos.mpr hp
  rw [le_div_iff₀ hp', mul_comm, ← abs_of_pos hp', ← abs_product]
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp h₁, abs_le.mp h₀, abs_le.mp hl]

/-- The denominator perturbation costs at most one more copy of the
absolute error. We use the empirical numerator bound, so the final
divisor is the ideal mass, even for signed test functions. -/
theorem ratio {x y v w e : ℚ} (h : |x| ≤ y) (hx : |x - v| ≤ e)
    (hy : |y - w| ≤ e) (he : e < w) :
    0 < y ∧ |x / y - v / w| ≤ 2 * e / w := by
  have hw : 0 < w := lt_of_le_of_lt ((abs_nonneg _).trans hy) he
  have hy' : 0 < y := by linarith [abs_le.mp hy]
  have hxy : |x/y| ≤ 1 := by
    apply le_of_mul_le_mul_right _ hy'
    rw [one_mul, ← abs_of_pos hy', ← abs_product, abs_of_pos hy',
      div_mul_cancel₀ _ hy'.ne']
    exact h
  refine ⟨hy', ?_⟩
  rw [le_div_iff₀ hw, ← abs_of_pos hw, ← abs_product, abs_of_pos hw, sub_mul, div_mul_cancel₀ _ hw.ne']
  have H : x / y * w - v = x - v + (w-y)*(x/y) := by
    rw [sub_mul, mul_div_cancel₀ _ hy'.ne']
    ring
  rw [H]
  apply (abs_add_le _ _).trans
  rw [abs_product, abs_sub_comm w y, two_mul]
  exact add_le_add hx ((mul_le_of_le_one_right (abs_nonneg _) hxy).trans hy)


namespace Tests
variable [Fintype U] (T : Tests G A C U Y)
def sumOn (μ : G → ℚ) (a : Y) (W : A → Prop) (f : A → ℚ) :=
  mass μ (T.draw a (restrict W f))

theorem numerator {μ m : G → ℚ} (hm : ∀ g, 0 ≤ μ g ∧ μ g ≤ m g)
    (a : Y) (W : A → Prop) (f : A → ℚ) (hf : ∀ l, |f l| ≤ 1) :
    |T.sumOn μ a W f| ≤ T.sumOn m a W (fun _ => 1) := by
  unfold sumOn mass
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro g _
  by_cases ha : T.code g = a
  · by_cases hw : W (T.label g)
    · simp only [draw, restrict, if_pos ha, if_pos hw, mul_one]
      rw [abs_product, abs_of_nonneg (hm g).1]
      exact (mul_le_of_le_one_right (hm g).1 (hf _)).trans (hm g).2
    · simp [draw, ha, restrict, hw]
  · simp [draw, ha]

variable [Fintype C] [Nonempty U]
theorem difference {μ ν : G → ℚ} {e : ℚ}
    (he : ∀ u c, |atom μ (T.q u) c - atom ν (T.q u) c| ≤ e)
    (a : Y) (W : A → Prop) (f : A → ℚ) (hf : ∀ l, |f l| ≤ 1) :
    |T.sumOn μ a W f - T.sumOn ν a W f| ≤ (Fintype.card C : ℚ) * e := by
  apply T.estimate he
  intro l
  by_cases h : W l <;> simp [restrict, h, hf l]

theorem conditional {μ m ν : G → ℚ} {e : ℚ}
    (hm : ∀ g, 0 ≤ μ g ∧ μ g ≤ m g)
    (hn : ∀ u c, |atom μ (T.q u) c - atom ν (T.q u) c| ≤ e)
    (hd : ∀ u c, |atom m (T.q u) c - atom ν (T.q u) c| ≤ e)
    (a : Y) (W : A → Prop) (f : A → ℚ) (hf : ∀ l, |f l| ≤ 1)
    (he : (Fintype.card C : ℚ) * e < T.sumOn ν a W (fun _ => 1)) :
    0 < T.sumOn m a W (fun _ => 1) ∧
    |T.sumOn μ a W f / T.sumOn m a W (fun _ => 1) -
      T.sumOn ν a W f / T.sumOn ν a W (fun _ => 1)| ≤
    2 * ((Fintype.card C : ℚ) * e) / T.sumOn ν a W (fun _ => 1) :=
  ratio (T.numerator hm a W f hf) (T.difference hn a W f hf)
    (T.difference hd a W (fun _ => 1) (fun _ => by rw [abs_of_pos (zero_lt_one : (0 : ℚ) < 1)])) he

end Tests
end Selmer.Sampling

#print axioms Selmer.Sampling.Endpoints.bound
#print axioms Selmer.Sampling.Tests.estimate
#print axioms Selmer.Sampling.Tests.conditional

