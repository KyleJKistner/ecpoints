import Bridge.IntegralLimit

/-!
# The root action determines a separated cyclotomic module

Every additive map into a separated module commuting with the root
is linear. The source need not be separated, complete or primary.
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.Global.Adic
open Selmer KummerPreimage

variable {J κ : Type} [CommRing J] [StarRing J] [Field κ] {N : ℕ} (C : Cyclo.Data J κ N)
  {V W : Type*} [AddCommGroup V] [AddCommGroup W]
  (digits : Digits C.π)

include digits in
theorem linear_into [Module J V] [Module J W]
    (sep : Separates C.π W) (f : V →+ W) (h : ∀ x, f (C.u • x) = C.u • f x)
    (a : J) (x : V) : f (a • x) = a • f x := by
  have step (z : V) : f (C.π • z) = C.π • f z := by
    change f ((C.u - 1) • z) = (C.u - 1) • f z
    rw [sub_smul,one_smul,map_sub,h,sub_smul,one_smul]
  apply sep.eq
  intro k
  apply (reduce_eq _ _ _ _).mpr
  induction k generalizing a with
  | zero => exact ⟨_,by rw [pow_zero,one_smul]⟩
  | succ n ih =>
    obtain ⟨i,b,rfl⟩ := digits a
    obtain ⟨y,hy⟩ := ih b
    refine ⟨y,?_⟩
    rw [add_smul,add_smul,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul,
      mul_smul,mul_smul,map_add,map_zsmul,step,add_sub_add_left_eq_sub,
      ← smul_sub,hy,pow_succ',mul_smul]

def act (L : Module J V) (a : J) (x : V) : V :=
  letI := L
  a • x

include digits in
theorem unique (L R : Module J V) (sep : letI := R; Separates C.π V)
    (h : ∀ x, act L C.u x = act R C.u x) : L = R := by
  apply Module.ext
  exact funext fun a => funext fun x =>
    @linear_into J κ _ _ _ _ C V V _ _ digits L R sep (AddMonoidHom.id V) h a x

end ECPoints.Global.Adic

#print axioms ECPoints.Global.Adic.unique
