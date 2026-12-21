import Selmer.ArithInvCanonical

/-!
# The integral product formula is exact

Once the specified generator has invariant one, the compact trace
recovers the entire cokernel of localization in degree two. This also
proves the integral version of the exactness assumed only over the field.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithInv
open Boundary Primitive ContinuousFibre RawFibre ScalarRealization.Compact MixedTrace

variable {Γ S R : Type*} [Group Γ] [CommRing R] [Fintype S]
    {N : Γ → Filter Γ} {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)}
    {ω : Γ →* R} (T : MixedTrace.Data A ω N O) (inj : SelfInjective R)

theorem sum_local (x : ∀ w, cycles (ω.comp (A.loc w)) (O w)) :
    T.base inj (0,fun w => (x w).val) = ∑ w, T.inv w (x w) := by
  rw [T.base_local]
  exact Finset.sum_congr rfl fun w _ => T.localForm_eval inj w (x w)

variable [DecidableEq S] {v : S} {a : cycles (ω.comp (A.loc v)) (O v)}
    (gen : Spans A ω N O (A.atPlace v a.val)) (one : T.inv v a = 1)

include gen one inj in
theorem Spans.exact (x : ∀ w, H2 (ω.comp (A.loc w)) (O w)) :
    (∑ w, classInv T w (x w) = 0) ↔
      ∃ y : H2 ω N, ∀ w, restriction T.cont ω w y = x w := by
  constructor
  · intro zero
    choose z ez using fun w => cls_surjective _ _ (x w)
    let y : A.Top R := (0,fun w => (z w).val)
    have hy : y ∈ Z A ω N O := by
      refine ⟨(c3 R R N).zero_mem,fun w => (z w).property.1,map_zero _,?_⟩
      exact fun w g i j => congrFun (congrFun (congrFun
        (show d₂ (ω.comp (A.loc w)) (z w).val = 0 from (z w).property.2) g) i) j
    have e : T.base inj y = 0 := by
      unfold y
      rw [sum_local]
      refine (Finset.sum_congr rfl ?_).trans zero
      intro w _
      rw [← ez w,classInv_apply]
    have he := (gen.kernel (T.base_descends inj) ((T.base_value inj v a).trans one) hy).mp e
    obtain ⟨c,b,hc,hb,eq⟩ := he
    let u : cycles ω N := ⟨c,hc,congrArg Prod.fst eq⟩
    refine ⟨cls ω N u,fun w => ?_⟩
    rw [← ez w,restriction_cls,← sub_eq_zero,← map_sub]
    apply (cls_zero _).mpr
    refine ⟨b w,hb w,?_⟩
    have h : A.restrict₂ c w - Bar.s1 (ω.comp (A.loc w)) (b w) = (z w).val :=
      congrFun (congrArg Prod.snd eq) w
    change _ = A.restrict₂ c w - (z w).val
    rw [← h,sub_sub_cancel]
  · rintro ⟨y,ey⟩
    exact (Finset.sum_congr rfl fun w _ =>
      congrArg (classInv T w) (ey w).symm).trans (class_reciprocity T y)

end Selmer.ArithInv
#print axioms Selmer.ArithInv.sum_local
#print axioms Selmer.ArithInv.Spans.exact
