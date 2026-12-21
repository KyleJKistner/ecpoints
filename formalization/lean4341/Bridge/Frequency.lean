import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

/-!
# A finite union of fixed exceptional events

The same bound works with marked or unmarked samples. For frequencies
take reciprocal sample size as the weight. A shared denominator and a
common index set are essential.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Topology
namespace ECPoints.Frequency
open Finset Filter

variable {ι α B : Type*}
  (S : Finset ι) (w : ι → ℝ) (P Q : ι → Prop) (bad : B → ι → Prop)

def mass := ∑ i ∈ S, if P i then w i else 0

theorem bound (hw : ∀ i ∈ S, 0 ≤ w i) (T : Finset B)
    (h₁ : ∀ i, Q i → P i) (h₂ : ∀ i, (∀ b ∈ T, ¬bad b i) → P i → Q i) :
    0 ≤ mass S w P - mass S w Q ∧
      mass S w P - mass S w Q ≤ ∑ b ∈ T, mass S w (bad b) := by
  unfold mass
  rw [← sum_sub_distrib, sum_comm (s := T)]
  constructor
  · apply sum_nonneg
    intro i hi
    by_cases h : Q i
    · simp [h,h₁ _ h]
    · split <;> simp [hw i hi]
  · apply sum_le_sum
    intro i hi
    have nn (b : B) (_ : b ∈ T) : 0 ≤ if bad b i then w i else 0 := by
      split <;> simp [hw i hi]
    by_cases h : Q i
    · simpa [h,h₁ _ h] using sum_nonneg nn
    by_cases h' : P i
    · have he : ∃ b ∈ T, bad b i := by
        by_contra! hn
        exact h (h₂ i hn h')
      obtain ⟨b,hb,hbi⟩ := he
      simpa [h,h',hbi] using single_le_sum nn hb
    simpa [h,h'] using sum_nonneg nn

variable (l : Filter α) (A : α → Finset ι) (v : α → ι → ℝ)

theorem transfer (hw : ∀ a i, i ∈ A a → 0 ≤ v a i) (T : Finset B)
    (h₁ : ∀ i, Q i → P i) (h₂ : ∀ i, (∀ b ∈ T, ¬bad b i) → P i → Q i)
    (hb : ∀ b ∈ T, Tendsto (fun a => mass (A a) (v a) (bad b)) l (𝓝 0)) :
    Tendsto (fun a => mass (A a) (v a) P - mass (A a) (v a) Q) l (𝓝 0) := by
  have h a := bound (A a) (v a) P Q bad (hw a) T h₁ h₂
  apply squeeze_zero (fun a => (h a).1) (fun a => (h a).2)
  have hs := tendsto_finsetSum (a := fun _ => (0 : ℝ)) T hb
  simpa using hs

theorem same_limit {u z : α → ℝ} {c : ℝ} (h : Tendsto (fun a => u a - z a) l (𝓝 0)) :
    Tendsto u l (𝓝 c) ↔ Tendsto z l (𝓝 c) := by
  constructor
  · intro hu
    simpa using hu.sub h
  · intro hz
    simpa using h.add hz

end ECPoints.Frequency
#print axioms ECPoints.Frequency.transfer
