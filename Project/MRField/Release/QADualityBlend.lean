import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.BigOperators

/-!
# Simultaneous scalar extension of direct and opposite actions

Retain the common coefficients and the two integral lifts, including
when taking products. No independence of the generators is needed.
-/
noncomputable section
set_option autoImplicit false
namespace QADuality
variable (A : Type) [CommRing A] {B R : Type} [Ring B] [Ring R] [Algebra A R]
    (ι : B →+* R) (H : B → B → Prop)

inductive Blend : R → R → Prop
  | pure {x y : B} : H x y → Blend (ι x) (ι y)
  | add {x y z w : R} : Blend x y → Blend z w → Blend (x+z) (y+w)
  | smul (c : A) {x y : R} : Blend x y → Blend (c • x) (c • y)

namespace Blend
variable {A ι H} {x y z w : R}

theorem mul (comp : ∀ {u v r s}, H u v → H r s → H (u*r) (s*v))
    (h : Blend A ι H x y) (k : Blend A ι H z w) :
    Blend A ι H (x*z) (w*y) := by
  induction h with
  | add _ _ ih ik => rw [add_mul,mul_add]; exact ih.add ik
  | smul c _ ih => rw [smul_mul_assoc,mul_smul_comm]; exact ih.smul c
  | pure h =>
    induction k with
    | pure k => rw [← map_mul,← map_mul]; exact pure (comp h k)
    | add _ _ ih ik => rw [mul_add,add_mul]; exact ih.add ik
    | smul c _ ih => rw [mul_smul_comm,smul_mul_assoc]; exact ih.smul c

theorem family (h : Blend A ι H x y) :
    ∃ (I : Type) (_ : Fintype I) (u v : I → B) (c : I → A), (∀ i, H (u i) (v i)) ∧
      x = ∑ i, c i • ι (u i) ∧ y = ∑ i, c i • ι (v i) := by
  classical
  induction h with
  | @pure u v h =>
    exact ⟨Unit,inferInstance,fun _ => u,fun _ => v,fun _ => 1,fun _ => h,by simp,by simp⟩
  | smul c _ ih =>
    obtain ⟨I,fi,u,v,d,t,rfl,rfl⟩ := ih
    exact ⟨I,fi,u,v,fun i => c*d i,t,by simp only [Finset.smul_sum,mul_smul],
      by simp only [Finset.smul_sum,mul_smul]⟩
  | add _ _ ih ik =>
    obtain ⟨I,fi,u,v,c,t,rfl,rfl⟩ := ih
    obtain ⟨J,fj,f,g,d,s,rfl,rfl⟩ := ik
    refine ⟨I ⊕ J,inferInstance,Sum.elim u f,Sum.elim v g,Sum.elim c d,?_,?_,?_⟩
    · rintro (i|j)
      · exact t i
      · exact s j
    · rw [Fintype.sum_sum_type]; rfl
    · rw [Fintype.sum_sum_type]; rfl

end Blend
end QADuality
#print axioms QADuality.Blend.mul
#print axioms QADuality.Blend.family
