import MRField.UniformSwap
import MRChecks.ResidualTail

/-! # Exact one-coordinate histories in a product of finite choices -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 570000
namespace MRField.Sampling.Uniform
open Finset Function MRChecks MRChecks.Quotas MRChecks.Histories
open scoped Classical BigOperators
variable {I H : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  [∀ i, Nonempty (X i)] (j : I)


def other (x : (∀ i, X i)) := update x j (Classical.arbitrary (X j))

def sectionAt (r : (∀ i, X i)) : Finset (∀ i, X i) := univ.filter fun x => other j x = r

omit [Fintype I] [∀ i, Fintype (X i)] in
theorem identical {x y : (∀ i, X i)} : other j x = other j y ↔ ∀ k, k ≠ j → x k = y k := by
  constructor
  · intro h k hk
    simpa only [other,update_of_ne hk] using congrFun h k
  intro h
  funext k
  by_cases hk : k = j
  · subst k; simp [other]
  simp only [other,update_of_ne hk,h k hk]

theorem change_iff {r x : (∀ i, X i)} (h : x ∈ sectionAt j r) (y : (∀ i, X i)) :
    y ∈ sectionAt j r ↔ y = update x j (y j) := by
  rw [sectionAt,mem_filter,← (mem_filter.mp h).2,identical]
  constructor
  · intro e
    funext k
    by_cases hk : k = j
    · subst k; simp
    rw [update_of_ne hk,e.2 k hk]
  intro e
  refine ⟨mem_univ _,fun k hk => ?_⟩
  exact (congrFun e k).trans (update_of_ne hk _ _)

theorem section_sum {r x : (∀ i, X i)} (h : x ∈ sectionAt j r) (f : (∀ i, X i) → ℝ) :
    ∑ y ∈ sectionAt j r, f y = ∑ u : X j, f (update x j u) := by
  have e : sectionAt j r = univ.image (fun u : X j => update x j u) := by
    ext y
    rw [change_iff j h,mem_image]
    constructor
    · exact fun h' => ⟨_,mem_univ _,h'.symm⟩
    rintro ⟨u,_,rfl⟩
    rw [update_self]
  rw [e,sum_image]
  intro a _ b _ hab
  simpa only [update_self] using congrFun hab j

theorem section_bound {r x : (∀ i, X i)} (h : x ∈ sectionAt j r)
    (F : Finset (∀ i, X i)) (w δ : ℝ) (hw : 0 ≤ w)
    (hi : prob (fun u : X j => update x j u ∈ F) ≤ δ) :
    (∑ y ∈ sectionAt j r, if y ∈ F then w else 0) ≤ δ * ∑ _y ∈ sectionAt j r, w := by
  rw [section_sum j h,section_sum j h,sum_const,card_univ,nsmul_eq_mul]
  rw [prob,Fintype.expect_eq_sum_div_card,div_le_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := X j)))] at hi
  have h' := mul_le_mul_of_nonneg_right hi hw
  rw [Finset.sum_mul,mul_assoc] at h'
  simpa only [ite_mul,one_mul,zero_mul] using h'

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.section_bound
