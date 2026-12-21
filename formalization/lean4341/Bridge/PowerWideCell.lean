import Bridge.PowerWideColumns

/-!
# One-class contraction in a complete history cell

Each old class is tested separately across the possible new primes.
Only paths that survive need satisfy the upper bound on the new rank.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7300
namespace ECPoints.PowerLocal

open Module Selmer.WidthTwo
open scoped Classical

variable {Ω k V : Type*} [Field k] [Fintype k] [AddCommGroup V] [Module k V]
  {W : Ω → Type*} [∀ ω, AddCommGroup (W ω)] [∀ ω, Module k (W ω)]
  (s : Finset Ω) (μ : Ω → ℚ) (S : Submodule k V) (L : ∀ ω, V →ₗ[k] W ω)

def SingleAt : Prop :=
  ∀ x ∈ S, x ≠ 0 →
    (Fintype.card k : ℚ)^2 * (∑ ω ∈ s, if L ω x = 0 then μ ω else 0) ≤
      (1 + 4/45 * ((Fintype.card k : ℚ)-1)) * ∑ ω ∈ s, μ ω

theorem next_upper (k : Type*) [Zero k] {h r n : ℕ}
    (le : n + 2*r ≤ h+2) : n ≤ nextHeight h r (0:k) 0 := by
  simp only [nextHeight, and_true]
  split_ifs <;> omega

theorem dominates [∀ ω, FiniteDimensional k (W ω)] [FiniteDimensional k S]
    (U : ∀ ω, Submodule k (W ω))
    (dim : ∀ ω ∈ s, finrank k (U ω) = 2) (le : ∀ ω ∈ s, S.map (L ω) ≤ U ω)
    (single : SingleAt s μ S L)
    {old new : Ω → ℕ} {before after : Ω → Prop}
    (prev : ∀ ω ∈ s, before ω ∧ old ω = finrank k S)
    (bound : ∀ ω ∈ s, after ω → new ω + 2*finrank k (S.map (L ω)) ≤ finrank k S + 2) :
    OneClass.Dominated k μ s old new before after := by
  let B := Module.finBasis k S
  choose! A rank zero using fun ω hω =>
    read_columns S B (L ω) (U ω) (dim ω hω) (le ω hω)
  refine .inr ⟨finrank k S,A,0,0,prev,?_,?_⟩
  · intro x hx
    have ht := single _ (Fintype.linearCombination k B x).property (combination_ne S B hx)
    refine le_trans (le_of_eq (congrArg (_ * ·) (Finset.sum_congr rfl ?_))) ht
    intro ω hω
    simp only [zero ω hω x]
  · intro ω hω ha
    apply next_upper
    rw [rank ω hω]
    exact bound ω hω ha

end ECPoints.PowerLocal
#print axioms ECPoints.PowerLocal.dominates
