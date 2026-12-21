import Selmer.ArithInvCyclic

/-!
# The product formula and integral H² isomorphisms

For each finite place where the prescribed residual invariant is an
isomorphism, the new integral invariant is an isomorphism too.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithInv
open Primitive Boundary Filter ContinuousFibre Bar ScalarRealization
  ScalarRealization.Compact

variable {Γ S R k : Type*} [CommRing R] [Field k] [Group Γ]
  {θ : R →+* k} {t : R} {ω : Γ →* R} {χ : Γ →* k}
  {N : Γ → Filter Γ} {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)}

theorem Step.unit [Finite R] (D : Step θ t) {a : R} (nz : θ a ≠ 0) : IsUnit a := by
  have h : Function.Injective (fun r => r * a) := by
    intro x y e
    change x * a = y * a at e
    by_contra ne
    have eq : (x-y)*a = (x-y)*0 := by rw [sub_mul,e,sub_self,mul_zero]
    exact nz ((D.cancel (sub_ne_zero.mpr ne) eq).trans (map_zero θ))
  obtain ⟨r,hr⟩ := (Finite.injective_iff_surjective.mp h) 1
  exact ⟨⟨a,r,(mul_comm _ _).trans hr,hr⟩,rfl⟩

variable [Fintype S] (T : MixedTrace.Data A ω N O)

def classInv (v : S) : H2 (ω.comp (A.loc v)) (O v) →ₗ[R] R :=
  (boundaries (ω.comp (A.loc v)) (O v)).liftQ (T.inv v) (by
    intro z hz
    obtain ⟨b,hb,e⟩ := (cls_zero z).mp ((Submodule.Quotient.mk_eq_zero _).mpr hz)
    have hu : z = ⟨_,MixedTrace.cob_mem (T.mul v) (T.lc v) b hb⟩ := Subtype.ext e.symm
    rw [hu]
    exact T.boundary v b hb)

theorem classInv_apply (v : S) (z : MixedTrace.cycles (ω.comp (A.loc v)) (O v)) :
    classInv T v (cls (ω.comp (A.loc v)) (O v) z) = T.inv v z := rfl

theorem class_reciprocity (x : H2 ω N) :
    ∑ v, classInv T v (restriction T.cont ω v x) = 0 := by
  obtain ⟨z,rfl⟩ := cls_surjective _ _ x
  exact T.reciprocity z

variable {n : ℕ} {θ : ZMod n →+* k} {t : ZMod n} {ω : Γ →* ZMod n}
    {K : ∀ v, Conditions (χ.comp (A.loc v)) (O v)}
    {I : ∀ v, (K v).H2 →ₗ[k] k} {T : MixedTrace.Data A ω N O}
    {char : ∀ g, θ (ω g) = χ g}

theorem Matches.bijective (matchInv : Matches (K := K) T char I)
    (hn : 0 < n) (D : Step θ t) (v : S)
    (van : Vanishing (χ.comp (A.loc v)) (O v)) (hi : Function.Bijective (I v)) :
    Function.Bijective (classInv T v) := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨x,hx⟩ := hi.2 1
  obtain ⟨b,rfl⟩ := (K v).cls_surjective x
  have hchar : ∀ g, θ ((ω.comp (A.loc v)) g) = (χ.comp (A.loc v)) g :=
    fun g => char (A.loc v g)
  obtain ⟨z,ez⟩ := lift_cycle D hchar (T.mul v) (T.lc v) van b
  apply bijective_of_generate _ _ (generate D hchar (T.lc v) (I v) hi.1 z b ez hx)
  apply D.unit
  have e : (⟨_,MixedTrace.reduce_cycle θ char v z⟩ :
      ScalarRealization.cycles (χ.comp (A.loc v)) (O v)) = b :=
    Subtype.ext (funext fun g => funext (ez g))
  rw [classInv_apply,matchInv v z,e,hx]
  exact one_ne_zero

end Selmer.ArithInv

#print axioms Selmer.ArithInv.class_reciprocity
#print axioms Selmer.ArithInv.Matches.bijective
