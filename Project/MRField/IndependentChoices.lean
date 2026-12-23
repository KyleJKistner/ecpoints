import MRField.BoardBound
import MRField.GainBound

/-! # From independent labelled places with fixed gains to a residual rank process -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace MRField.Ambient
open SAV Isogeny Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime]
  (N : Candidates A p a l)
open Sampling Sampling.Uniform MRChecks.Quotas Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  [∀ i, Nonempty (X i)]

structure Choices (X : I → Type) where
  θ : (∀ i, X i) → Labels k p a
  place : ∀ i, X i → Marked
  fixed : Finset I
  live : I → Prop
  split : I → Bool
  base : ∀ i, X i
  isolated : ∀ i ∈ fixed, Subsingleton (X i)
  disjoint : ∀ i ∈ fixed, ¬ live i
  varies : ∀ i, split i = true → live i
  distinct : ∀ x : ∀ i, X i, Injective (fun i => site k (place i (x i)))
  determines : ∀ x y : ∀ i, X i, ∀ i, x i = y i → ∀ g ∈ groupAt k (place i (x i)),
    θ x (place i (x i)) g = θ y (place i (x i)) g
  gains : ∀ H i (x : ∀ i, X i), gain N H (θ x) (place i (x i)) = gain N H (θ base) (place i (base i))

namespace Choices
variable {N} (R : Choices N X)

def indices (u : Finset I) := R.fixed ∪ u.filter R.live
def mark (x : ∀ i, X i) (i : I) := R.place i (x i)
def sites (u : Finset I) (x : ∀ i, X i) := (R.indices u).image (R.mark x)
def cost (H : Block N) (i : I) := gain N H (R.θ R.base) (R.mark R.base i)
def charges (H : Block N) (i : I) : ℤ := if R.live i then R.cost H i else 0
def outside (H : Block N) : ℝ := ∑ i ∈ R.fixed, (R.cost H i : ℝ)

theorem unchanged (u : Finset I) (j : I) (hj : j ∉ u) (x : ∀ i, X i) (y : X j)
    (i : I) (hi : i ∈ R.indices u) : update x j y i = x i := by
  by_cases he : i = j
  · subst i
    have h : j ∈ R.fixed := (mem_union.mp hi).resolve_right fun hu => hj (mem_filter.mp hu).1
    exact (R.isolated j h).elim _ _
  exact update_of_ne he _ _

theorem held (u : Finset I) (j : I) (hj : j ∉ u) (x : ∀ i, X i) (y : X j) :
    R.sites u (update x j y) = R.sites u x := by
  apply image_congr
  intro i hi
  exact congrArg (R.place i) (R.unchanged u j hj x y i hi)

theorem previous (u : Finset I) (j : I) (hj : j ∉ u) (x : ∀ i, X i) (y : X j) :
    same (R.sites u x) (R.θ (update x j y)) (R.θ x) := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  intro g hg
  exact (R.determines x _ i (R.unchanged u j hj x y i hi).symm g hg).symm

def board : Board N X where
  θ := R.θ
  s := R.sites
  atIndex := R.place
  live := R.live
  split := R.split
  w := R.charges
  out := R.outside
  held := R.held
  sameBefore := R.previous
  adding u j _ hj x := by
    rw [sites,indices,filter_insert,if_pos hj,union_insert,image_insert]
    rfl
  constant j hj H x := by
    rw [charges,if_pos hj]
    exact R.gains H j x
  skip j hj := by
    refine ⟨Bool.eq_false_iff.mpr (fun h => hj (R.varies j h)),fun H => ?_,fun u _ x => ?_⟩
    · simp only [charges,hj,↓reduceIte]
    rw [sites,indices,filter_insert,if_neg hj]
    rfl

end Choices
end MRField.Ambient
#print axioms MRField.Ambient.Choices.board
