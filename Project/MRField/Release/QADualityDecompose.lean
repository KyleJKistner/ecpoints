import MRField.Release.QADualitySimple
import Mathlib.Data.Fintype.BigOperators

/-!
# A finite orthogonal decomposition by equivariant idempotents

The recursion applies also to a preassigned corner and returns summands
living on both sides of that corner.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 460000
namespace QADuality.Constituents
open OAI.NumberTheory.Transcendence.Groups Module
open scoped Classical
variable {k G V : Type} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V}

structure Family (ρ : Representation k G V) (E : Module.End k V) {I : Type} [Fintype I]
    (p : I → Module.End k V) : Prop where
  idem : ∀ i, Idem ρ (p i)
  inside : ∀ i, Inside E (p i)
  simple : ∀ i, Simple ρ (LinearMap.range (p i))
  orthogonal : ∀ i j, i ≠ j → p i * p j = 0
  sum : ∑ i, p i = E

variable {E P : Module.End k V} {I : Type} [Fintype I] {p : I → Module.End k V}

theorem insert (h : Idem ρ E) (g : Idem ρ P) (t : Inside E P)
    (s : Simple ρ (LinearMap.range P)) (tail : Family ρ (E-P) p) :
    Family ρ E (fun i : Option I => i.elim P p) := by
  constructor
  · rintro (_|i)
    · exact g
    · exact tail.idem i
  · rintro (_|i)
    · exact t
    · exact (t.sub h).trans (tail.inside i)
  · rintro (_|i)
    · exact s
    · exact tail.simple i
  · rintro (_|i) (_|j) hn
    · exact (hn rfl).elim
    · change P * p j = 0
      calc
        _ = P * ((E-P) * p j) := congrArg (P * ·) (tail.inside j).left.symm
        _ = 0 := by rw [← mul_assoc,mul_sub,t.right,g.square,sub_self,zero_mul]
    · change p i * P = 0
      calc
        _ = p i * (E-P) * P := congrArg (· * P) (tail.inside i).right.symm
        _ = 0 := by rw [mul_assoc,sub_mul,t.left,g.square,sub_self,mul_zero]
    · exact tail.orthogonal i j (fun e => hn (congrArg some e))
  · rw [Fintype.sum_option]
    change P + (∑ i, p i) = E
    rw [tail.sum,add_comm,sub_add_cancel]

variable [FiniteDimensional k V]

theorem decompose (ss : ρ.IsSemisimpleRepresentation) (E : Module.End k V) (h : Idem ρ E) :
    ∃ (I : Type) (_ : Fintype I) (p : I → Module.End k V), Family ρ E p := by
  by_cases z : E = 0
  · subst E
    refine ⟨Empty,inferInstance,fun _ => 0,?_⟩
    exact ⟨(fun i => nomatch i),(fun i => nomatch i),(fun i => nomatch i),(fun i => nomatch i),by simp⟩
  obtain ⟨P,g,t,s⟩ := split ss h z
  have lt := Submodule.finrank_lt_finrank_of_lt (sub_lt h g t s.nonzero)
  obtain ⟨I,fi,p,f⟩ := decompose ss (E-P) (h.sub g t)
  exact ⟨Option I,inferInstance,_,insert h g t s f⟩
termination_by finrank k (LinearMap.range E)

theorem exists_family (ss : ρ.IsSemisimpleRepresentation) :
    ∃ (I : Type) (_ : Fintype I) (p : I → Module.End k V), Family ρ 1 p :=
  decompose ss 1 ⟨one_mul _,fun _ => Commute.one_left _⟩

end QADuality.Constituents
#print axioms QADuality.Constituents.decompose
#print axioms QADuality.Constituents.exists_family
