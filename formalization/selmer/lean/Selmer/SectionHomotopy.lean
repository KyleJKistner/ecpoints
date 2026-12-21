import Selmer.SectionOmission

/-!
# Omission followed by insertion at silent places

With zero positive terms at the extra sites, the kernel of omission is
a sum of shifted local complexes. The negative of the local contraction
contracts this kernel. Projecting first to the kernel gives a homotopy
from section after omission to the identity in degrees zero through two.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ExcisionTrace.Retain
open Filter Primitive Boundary Bar RawFibre Subcomplex ContinuousFibre

variable {Γ S T E V : Type*} [Group Γ] [CommRing E] [AddCommGroup V] [Module E V]
  {A : Sites Γ S} {L : Γ →* Module.End E V} {N : Γ → Filter Γ}
  {O : ∀ v, A.D v → Filter (A.D v)} (e : Retain S T) (F : Diagram A L N O)

structure ZeroTerms : Prop where
  zero : ∀ v ∉ Set.range e.i, (F.pos v).u0 = ⊥
  one : ∀ v ∉ Set.range e.i, (F.pos v).u1 = ⊥
  two : ∀ v ∉ Set.range e.i, (F.pos v).u2 = ⊥

namespace Silent

variable {e F} {K : Diagram (e.old A) L N (e.filters A O)}
  (C : e.Silent F K) (u : e.ZeroTerms F)

open scoped Classical in
private def k₂ (y : F.Y) (v : S) : V :=
  if h : v ∉ Set.range e.i then -(C.local_silent v h).one (y.val.2.2 v) else 0

open scoped Classical in
private def k₃ (z : F.Z) (v : S) : A.D v → V :=
  if h : v ∉ Set.range e.i then -(C.local_silent v h).two (z.val.2.2 v) else 0

def contract₂ : F.Y →ₗ[E] F.X where
  toFun y := ⟨(0,0,C.k₂ y),(F.mem_X _).mpr
    ⟨(c1 E V N).zero_mem, fun v => (F.pos v).u1.zero_mem⟩⟩
  map_add' a b := by
    apply Subtype.ext
    refine Prod.ext (zero_add _).symm (Prod.ext (zero_add _).symm (funext fun v => ?_))
    change C.k₂ (a + b) v = C.k₂ a v + C.k₂ b v
    by_cases h : v ∈ Set.range e.i <;> simp [k₂,h,add_comm]
  map_smul' a b := by
    apply Subtype.ext
    refine Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm (funext fun v => ?_))
    change C.k₂ (a • b) v = a • C.k₂ b v
    by_cases h : v ∈ Set.range e.i <;> simp [k₂,h]

private theorem k₃_lc (z : F.Z) (v : S) : LC₁ (O v) (C.k₃ z v) := by
  by_cases h : v ∉ Set.range e.i
  · rw [k₃,dif_pos h]
    exact (c1 E V (O v)).neg_mem
      ((C.local_silent v h).continuous_two (C.mem v h) (((F.mem_Z _).mp z.property).2.2 v))
  · rw [k₃,dif_neg h]
    exact (c1 E V (O v)).zero_mem

def contract₃ : F.Z →ₗ[E] F.Y where
  toFun z := ⟨(0,0,C.k₃ z),(F.mem_Y _).mpr
    ⟨(c2 E V N).zero_mem, fun v => (F.pos v).u2.zero_mem, C.k₃_lc z⟩⟩
  map_add' a b := by
    apply Subtype.ext
    refine Prod.ext (zero_add _).symm (Prod.ext (zero_add _).symm (funext fun v => ?_))
    change C.k₃ (a + b) v = C.k₃ a v + C.k₃ b v
    by_cases h : v ∈ Set.range e.i <;> simp [k₃,h,add_comm]
  map_smul' a b := by
    apply Subtype.ext
    refine Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm (funext fun v => ?_))
    change C.k₃ (a • b) v = a • C.k₃ b v
    by_cases h : v ∈ Set.range e.i <;> simp [k₃,h]


include u in
theorem kernel_zero (w : F.B) (hw : Arrow.Fits.zero C.bottom w = 0) : w = 0 := by
  apply Subtype.ext
  refine Prod.ext (congrArg (fun x : K.B => x.val.1) hw) (funext fun v => ?_)
  by_cases h : v ∈ Set.range e.i
  · obtain ⟨t,rfl⟩ := h
    exact congrArg (fun x : K.B => x.val.2 t) hw
  · have hm := (F.mem_B _).mp w.property v
    rw [u.zero v h] at hm
    exact (Submodule.mem_bot E).mp hm

include u in
theorem kernel_one (x : F.X) (hx : C.fits.one x = 0) :
    C.contract₂ (F.differential₁ x) = x := by
  have hglob : x.val.1 = 0 := congrArg (fun y : K.X => y.val.1) hx
  have hp (v : S) : x.val.2.1 v = 0 := by
    by_cases h : v ∈ Set.range e.i
    · obtain ⟨t,rfl⟩ := h
      exact congrArg (fun y : K.X => y.val.2.1 t) hx
    · have hm := ((F.mem_X _).mp x.property).2 v
      rw [u.one v h] at hm
      exact (Submodule.mem_bot E).mp hm
  apply Subtype.ext
  refine Prod.ext hglob.symm (Prod.ext (funext fun v => (hp v).symm) (funext fun v => ?_))
  change C.k₂ (F.differential₁ x) v = x.val.2.2 v
  by_cases h : v ∈ Set.range e.i
  · rw [k₂,dif_neg (not_not.mpr h)]
    obtain ⟨t,rfl⟩ := h
    exact (congrArg (fun y : K.X => y.val.2.2 t) hx).symm
  · have he : (F.differential₁ x).val.2.2 v =
        -d0 (L.comp (A.loc v)) (x.val.2.2 v) := by
      funext g
      change x.val.1 _ - x.val.2.1 v g - _ = _
      rw [hglob,hp v,Pi.zero_apply,Pi.zero_apply,sub_zero,zero_sub]
      rfl
    rw [k₂,dif_pos h,he,map_neg,(C.local_silent v h).low,neg_neg]

include u in
theorem kernel_two (y : F.Y) (hy : C.fits.two y = 0) :
    F.differential₁ (C.contract₂ y) + C.contract₃ (F.differential₂ y) = y := by
  have hglob : y.val.1 = 0 := congrArg (fun z : K.Y => z.val.1) hy
  have hp (v : S) : y.val.2.1 v = 0 := by
    by_cases h : v ∈ Set.range e.i
    · obtain ⟨t,rfl⟩ := h
      exact congrArg (fun z : K.Y => z.val.2.1 t) hy
    · have hm := ((F.mem_Y _).mp y.property).2.1 v
      rw [u.two v h] at hm
      exact (Submodule.mem_bot E).mp hm
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext (funext fun v => ?_) (funext fun v => ?_))
  · change d1 L 0 + 0 = y.val.1
    rw [hglob]
    funext g h
    simp [d1]
  · change d1 (L.comp (A.loc v)) 0 + 0 = y.val.2.1 v
    rw [hp]
    funext g h
    simp [d1]
  · change (fun g => (0 : V) - 0 - d0 (L.comp (A.loc v)) (C.k₂ y v) g) +
      C.k₃ (F.differential₂ y) v = y.val.2.2 v
    by_cases h : v ∈ Set.range e.i
    · rw [k₂,k₃,dif_neg (not_not.mpr h),dif_neg (not_not.mpr h)]
      obtain ⟨t,rfl⟩ := h
      have hc : y.val.2.2 (e.i t) = 0 := congrArg (fun z : K.Y => z.val.2.2 t) hy
      rw [hc]
      funext g
      simp [d0]
    · have he : (F.differential₂ y).val.2.2 v =
          -d1 (L.comp (A.loc v)) (y.val.2.2 v) := by
        change (fun g l => y.val.1 (A.loc v g) (A.loc v l)) - y.val.2.1 v - _ = _
        rw [hglob,hp v]
        rw [sub_zero]; exact zero_sub _
      rw [k₂,k₃,dif_pos h,dif_pos h,he,map_neg,(C.local_silent v h).mid,neg_neg]
      funext g
      simp only [Pi.add_apply,Pi.sub_apply,d0,map_neg]
      abel


/-- Project to the kernel of omission, then use the local contraction. -/
def homotopy₂ : F.Y →ₗ[E] F.X :=
  C.contract₂.comp (LinearMap.id - C.two.comp C.fits.two)

def homotopy₃ : F.Z →ₗ[E] F.Y :=
  C.contract₃.comp (LinearMap.id - C.three.comp (C.fits.three C.high))

include u in
theorem section_zero (w : F.B) :
    C.zero (Arrow.Fits.zero C.bottom w) = w := by
  apply sub_eq_zero.mp
  apply C.kernel_zero u
  rw [map_sub,C.drop_zero,sub_self]

include u in
theorem section_one (x : F.X) :
    C.one (C.fits.one x) + C.homotopy₂ (F.differential₁ x) = x := by
  have h := C.kernel_one u (x - C.one (C.fits.one x))
    (by rw [map_sub,C.drop_one,sub_self])
  rw [map_sub,C.comm,C.fits.comm] at h
  change C.one (C.fits.one x) + C.contract₂ (F.differential₁ x -
    C.two (C.fits.two (F.differential₁ x))) = x
  rw [h,add_sub_cancel]

include u in
theorem section_two (y : F.Y) :
    C.two (C.fits.two y) + F.differential₁ (C.homotopy₂ y) +
      C.homotopy₃ (F.differential₂ y) = y := by
  have h := C.kernel_two u (y - C.two (C.fits.two y))
    (by rw [map_sub,C.drop_two,sub_self])
  rw [map_sub F.differential₂,C.comm_two,C.fits.comm_two C.high] at h
  change C.two (C.fits.two y) + F.differential₁ (C.contract₂ (y - C.two (C.fits.two y))) +
    C.contract₃ (F.differential₂ y - C.three (C.fits.three C.high (F.differential₂ y))) = y
  rw [add_assoc,h,add_sub_cancel]

#print axioms kernel_one
#print axioms kernel_two
#print axioms section_zero
#print axioms section_one
#print axioms section_two

end Silent
end Selmer.ExcisionTrace.Retain

