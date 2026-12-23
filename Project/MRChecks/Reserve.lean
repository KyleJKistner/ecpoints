import MRChecks.Scalar
import MRChecks.Translation

/-!
# One split position randomizes all incoming labels

A prime with a ramified radical at exactly one coordinate supplies the
corresponding basis translation. This works over ZMod n for arbitrary
positive n, including prime powers. The last statement permits any
bounded event on the entire vector and an arbitrary fixed offset.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Reserve
open Finset MRChecks.Translation MRChecks.Fourier
open scoped BigOperators

variable {n : ℕ} [NeZero n] {I : Type} [Fintype I] [DecidableEq I]
  {Ω : Type} (κ : Ω → I → ZMod n)

theorem generated (single : ∀ i, Pi.single i 1 ∈ translations κ)
    (a : I → ZMod n) : a ∈ translations κ := by
  rw [← univ_sum_single a]
  apply AddSubgroup.sum_mem
  intro i _
  have eq : Pi.single i (a i) = (a i).val • (Pi.single i 1 : I → ZMod n) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [Pi.smul_apply, nsmul_eq_mul]
    · simp [Pi.single_eq_of_ne h]
  rw [eq]
  exact (translations κ).nsmul_mem (single i) _

theorem inertia {G : Type} [Group G] (read : G → I → ZMod n)
    (add : ∀ g h, read (g*h) = read g + read h)
    (ram : ∀ i, ∃ g, read g = Pi.single i 1)
    (a : I → ZMod n) : a ∈ translations read := by
  apply generated read _ a
  intro i
  obtain ⟨g,hg⟩ := ram i
  exact ⟨Equiv.mulRight g, fun s => (add s g).trans (by rw [hg])⟩

variable [Fintype Ω] [Nonempty Ω]

theorem independent (trans : ∀ a, a ∈ translations κ)
    (b : I → ZMod n) (f : (I → ZMod n) → ℝ) :
    (𝔼 s, f (b - κ s)) = 𝔼 a, f a := by
  have shift (a : I → ZMod n) :
      (𝔼 s, f (b - (κ s + a))) = 𝔼 s, f (b - κ s) := by
    obtain ⟨e,he⟩ := trans a
    exact Fintype.expect_equiv e _ _ fun s => by rw [he]
  have row (s : Ω) : (𝔼 a, f (b - (κ s + a))) = 𝔼 a, f a := by
    refine Fintype.expect_equiv ((Equiv.addLeft (κ s)).trans (Equiv.subLeft b)) _ _ ?_
    exact fun _ => rfl
  have h : (𝔼 a, 𝔼 s, f (b - (κ s + a))) = 𝔼 s, f (b - κ s) := by
    simp_rw [shift]
    simp
  rw [← h, expect_comm]
  simp_rw [row]
  simp

variable {U : Type} [Fintype U] {A : Type} [DecidableEq A] [Fintype A]

def prob (F : U → A) (a : A) := 𝔼 s, if F s = a then (1:ℝ) else 0

theorem mean (F : U → A) (f : A → ℝ) :
    (𝔼 s, f (F s)) = ∑ a, prob F a * f a := by
  unfold prob
  simp_rw [expect_mul]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro s _
  simp

/-- A test on all the substituted labels is allowed. No local-independence
assumption on that test appears. -/
theorem replace (empirical : U → I → ZMod n)
    (b : I → ZMod n) (f : (I → ZMod n) → ℝ) (bound : ∀ a, |f a| ≤ 1)
    (trans : ∀ a, a ∈ translations κ)
    (ε : ℝ) (scalar : ∀ χ, ‖mode (fun a => prob empirical a - prob κ a) χ‖ ≤ ε) :
    |(𝔼 s, f (b - empirical s)) - 𝔼 a, f a| ≤
      (Fintype.card (I → ZMod n) : ℝ) * ε := by
  rw [← independent κ trans b f, mean empirical (fun a => f (b-a)),
    mean κ (fun a => f (b-a)), ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _a : I → ZMod n, ε := by
      apply sum_le_sum
      intro a _
      rw [← sub_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (bound _)).trans (Conditioning.point _ scalar a)
    _ = _ := by simp

end MRChecks.Reserve
#print axioms MRChecks.Reserve.inertia
#print axioms MRChecks.Reserve.replace
