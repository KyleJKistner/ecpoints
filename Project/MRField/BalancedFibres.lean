import MRField.UniformChoice

/-!
# Passing from auxiliary experiments to their uniform marginal
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical


namespace Sites
open Finset
open scoped BigOperators
variable {Ω X D : Type} [Fintype Ω] [Fintype X] [Fintype D] {p : Ω → X} {c : ℝ}

structure EqualMass (p : Ω → X) (c : ℝ) : Prop where
  pos : 0 < c
  total : ∀ f : X → ℝ, (∑ s, f (p s)) = c * ∑ x, f x

theorem EqualMass.count (e : EqualMass p c) :
    (Fintype.card Ω : ℝ) = c * Fintype.card X := by
  simpa using e.total (fun _ => 1)

theorem EqualMass.expect (e : EqualMass p c) (f : X → ℝ) :
    (𝔼 s, f (p s)) = 𝔼 x, f x := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,e.total,e.count,
    mul_div_mul_left _ _ e.pos.ne']

theorem EqualMass.onto (e : EqualMass p c) : Function.Surjective p := by
  intro x
  by_contra h
  have hn : ∀ s, p s ≠ x := fun s he => h ⟨s,he⟩
  have hh := e.total (fun u => if u = x then 1 else 0)
  simp [hn] at hh
  exact e.pos.ne hh

theorem EqualMass.equiv (e : EqualMass p c) (b : X ≃ D) : EqualMass (b ∘ p) c := by
  refine ⟨e.pos,fun f => ?_⟩
  exact (e.total (f ∘ b)).trans (congrArg (c * ·) (b.sum_comp f))

def filterMap (p : Ω → X) (P : X → Prop) (s : {s : Ω // P (p s)}) :
    {x : X // P x} := ⟨p s.val,s.prop⟩

theorem EqualMass.restrict (e : EqualMass p c) (P : X → Prop) [DecidablePred P] :
    EqualMass (filterMap p P) c := by
  refine ⟨e.pos,fun f => ?_⟩
  have ht := e.total (fun x => if h : P x then f ⟨x,h⟩ else 0)
  rw [← Fintype.sum_subtype_add_sum_subtype (fun s => P (p s)),
    ← Fintype.sum_subtype_add_sum_subtype P] at ht
  have h₁ (x : {x // P x}) : P x.val := x.prop
  have h₂ (x : {x // ¬ P x}) : ¬ P x.val := x.prop
  have h₃ (s : {s // P (p s)}) : P (p s.val) := s.prop
  have h₄ (s : {s // ¬ P (p s)}) : ¬ P (p s.val) := s.prop
  simpa only [h₁,h₂,h₃,h₄,dite_true,dite_false,sum_const_zero,add_zero,filterMap] using ht

end Sites
end MRField
#print axioms MRField.Sites.EqualMass.expect
