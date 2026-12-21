import Mathlib.Algebra.Ring.Aut
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Scalar Hilbert 90 with finite descent

A normal subgroup fixes a multiplicative monoid whose translates
distinguish the cosets. Dedekind independence applied to that monoid
gives a nonzero weighted sum. The cocycle identity controls its
translates even if the action on the whole field does not factor
through the finite quotient.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.HilbertScalar

variable {Γ F : Type*} [Group Γ] [Field F] (A : Γ →* (F ≃+* F)) (a : Γ → F)

/-- The finite quotient acts faithfully on the fixed elements of its kernel. -/
def Descent : Prop :=
  ∃ U : Subgroup Γ, U.Normal ∧ Finite (Γ ⧸ U) ∧
    (∀ g h, g⁻¹ * h ∈ U → a g = a h) ∧
    ∀ g h, (∀ x, (∀ t ∈ U, A t x = x) → A g x = A h x) → g⁻¹ * h ∈ U

/-- An equivariant embedding of a field with a finite faithful action
supplies descent. The quotient map may even have proper image. -/
theorem Descent.of_field {K H : Type*} [Field K] [Group H] [Finite H]
    (q : Γ →* H) (B : H →* (K ≃+* K)) (faithful : Function.Injective B)
    (i : K →+* F) (act : ∀ g x, A g (i x) = i (B (q g) x))
    (constant : ∀ g h, q g = q h → a g = a h) : Descent A a := by
  have fin : Finite (Γ ⧸ q.ker) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange q).symm.toEquiv
  refine ⟨q.ker,inferInstance,fin,fun g h e => constant g h ?_,fun g h e => ?_⟩
  · rwa [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at e
  · rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
    apply faithful
    apply RingEquiv.ext
    intro x
    have inj : Function.Injective i := by
      intro u v huv
      by_contra h
      have bad := congrArg i (mul_inv_cancel₀ (sub_ne_zero.mpr h))
      rw [map_mul,map_sub,huv,sub_self,zero_mul,map_one] at bad
      exact zero_ne_one bad
    apply inj
    rw [← act,← act]
    apply e
    intro t ht
    rw [act,MonoidHom.mem_ker.mp ht,map_one]
    rfl

/-- It suffices to trivialize the cocycle on the kernel. -/
theorem Descent.of_kernel {K H : Type*} [Field K] [Group H] [Finite H]
    (q : Γ →* H) (B : H →* (K ≃+* K)) (faithful : Function.Injective B)
    (i : K →+* F) (act : ∀ g x, A g (i x) = i (B (q g) x))
    (coc : ∀ g h, a (g*h) = a g * A g (a h))
    (triv : ∀ g ∈ q.ker, a g = 1) : Descent A a := by
  apply Descent.of_field A a q B faithful i act
  intro g h e
  have ht := triv (g⁻¹*h) (by rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one,e])
  have hc := coc g (g⁻¹*h)
  rw [mul_inv_cancel_left,ht,map_one,mul_one] at hc
  exact hc.symm

private def fixed (U : Subgroup Γ) : Submonoid F where
  carrier := {x | ∀ t ∈ U, A t x = x}
  one_mem' := fun _ _ => map_one _
  mul_mem' hx hy t ht := by rw [map_mul,hx t ht,hy t ht]

/-- A geometric primitive for a nonvanishing multiplicative cocycle. -/
theorem primitive (nz : ∀ g, a g ≠ 0) (coc : ∀ g h, a (g*h) = a g * A g (a h))
    (desc : Descent A a) : ∃ x : F, x ≠ 0 ∧ ∀ g, A g x = a g * x := by
  classical
  obtain ⟨U,normal,fin,const,sep⟩ := desc
  letI : U.Normal := normal
  letI : Fintype (Γ ⧸ U) := Fintype.ofFinite _
  let f : (Γ ⧸ U) → fixed A U →* F :=
    fun t => (A t.out).toMonoidHom.comp (fixed A U).subtype
  have inj : Function.Injective f := by
    intro s t e
    have h := sep s.out t.out (fun x hx => DFunLike.congr_fun e ⟨x,hx⟩)
    exact (QuotientGroup.out_eq' s).symm.trans
      ((QuotientGroup.eq.mpr h).trans (QuotientGroup.out_eq' t))
  have li := (linearIndependent_monoidHom (fixed A U) F).comp _ inj
  have exists_ne : ∃ y : fixed A U, (∑ t : Γ ⧸ U, a t.out * f t y) ≠ 0 := by
    by_contra! h
    apply nz (1 : Γ ⧸ U).out
    apply (Fintype.linearIndependent_iff.mp li) (fun t => a t.out) _ 1
    funext y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    exact h y
  obtain ⟨y,hy⟩ := exists_ne
  let z := ∑ t : Γ ⧸ U, a t.out * f t y
  have eq (g : Γ) : a g * A g z = z := by
    unfold z
    rw [map_sum,Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (g : Γ ⧸ U)) _ _ (fun t => ?_)
    let s := (g : Γ ⧸ U) * t
    have e : ((g*t.out : Γ) : Γ ⧸ U) = (s.out : Γ ⧸ U) := by
      rw [QuotientGroup.mk_mul,QuotientGroup.out_eq',QuotientGroup.out_eq']
    have h := QuotientGroup.eq.mp e
    have hv : A g (f t y) = f s y := by
      have tfix := congrArg (A (g*t.out)) (y.property _ h)
      change (A (g*t.out) * A ((g*t.out)⁻¹ * s.out)) y.val = _ at tfix
      rw [← map_mul,mul_inv_cancel_left,map_mul A g t.out] at tfix
      exact tfix.symm
    rw [map_mul,← mul_assoc,← coc,const _ _ h,hv]
    rfl
  refine ⟨z⁻¹,inv_ne_zero hy,fun g => ?_⟩
  rw [map_inv₀]
  conv_rhs => rw [← eq g]
  rw [mul_inv,← mul_assoc,mul_inv_cancel₀ (nz g),one_mul]

theorem finite [Finite Γ] (faithful : Function.Injective A)
    (nz : ∀ g, a g ≠ 0) (coc : ∀ g h, a (g*h) = a g * A g (a h)) :
    ∃ x : F, x ≠ 0 ∧ ∀ g, A g x = a g * x :=
  primitive A a nz coc (Descent.of_field A a (MonoidHom.id Γ) A faithful
    (RingHom.id F) (fun _ _ => rfl) (fun _ _ h => congrArg a h))

end Selmer.HilbertScalar

#print axioms Selmer.HilbertScalar.Descent.of_field
#print axioms Selmer.HilbertScalar.Descent.of_kernel
#print axioms Selmer.HilbertScalar.primitive
#print axioms Selmer.HilbertScalar.finite
