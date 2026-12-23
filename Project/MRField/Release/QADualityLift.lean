import MRField.Release.QADualityDecompose

/-!
# Lifting a decomposition across a faithful action

Only the commuting operators need lifts. Faithfulness transfers all
equations back to the coefficient algebra before evaluating on the
arithmetic primary group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 460000
namespace QADuality.Constituents
open OAI.NumberTheory.Transcendence.Groups Module
open scoped Classical
variable {k G V : Type} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V}

variable {B : Type*} [Ring B] (f : B →+* Module.End k V)

structure System (ρ : Representation k G V) where
  I : Type
  finite : Fintype I
  element : I → B
  square : ∀ i, IsIdempotentElem (element i)
  orthogonal : ∀ i j, i ≠ j → element i * element j = 0
  sum : ∑ i ∈ @Finset.univ I finite, element i = 1
  equiv : ∀ i g, Commute (f (element i)) (ρ g)
  simple : ∀ i, Simple ρ (LinearMap.range (f (element i)))

attribute [instance] System.finite

theorem lift [FiniteDimensional k V] (ss : ρ.IsSemisimpleRepresentation)
    (inj : Function.Injective f)
    (span : ∀ E, (∀ g, Commute E (ρ g)) → E ∈ Set.range f) : Nonempty (System f ρ) := by
  obtain ⟨I,fi,p,t⟩ := exists_family ss
  choose e he using fun i => span (p i) (t.idem i).equiv
  refine ⟨⟨I,fi,e,?_,?_,?_,?_,?_⟩⟩
  · intro i
    apply inj
    rw [map_mul,he,(t.idem i).square]
  · intro i j h
    apply inj
    rw [map_mul,he,he,t.orthogonal i j h,map_zero]
  · apply inj
    rw [map_sum,map_one]
    exact (Finset.sum_congr rfl (fun i _ => he i)).trans t.sum
  · intro i
    rw [he]
    exact (t.idem i).equiv
  · intro i
    rw [he]
    exact t.simple i

end QADuality.Constituents
#print axioms QADuality.Constituents.lift
