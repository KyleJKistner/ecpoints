import Selmer.CycloDigits

/-!
# The root determines linearity on a primary module

A map preserving addition and the action of the cyclotomic root
preserves the action of every completed scalar. The same finite digit
induction upgrades stable additive subgroups to submodules.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6000

namespace ECPoints.Global.NorthBridge.PrimaryOrder
open Selmer KummerPreimage

variable {J k V W : Type*} [CommRing J] [StarRing J] [Field k]
  [AddCommGroup V] [AddCommGroup W] [Module J V] [Module J W]
  {p : ℕ} (C : Cyclo.Data J k p) (digits : Digits C.π)
  (primary : ∀ x : V, ∃ n : ℕ, C.π ^ n • x = 0)

include digits primary in
theorem linear_of_root (f : V →+ W) (h : ∀ x, f (C.u • x) = C.u • f x) (r : J) (x : V) :
    f (r • x) = r • f x := by
  have step (x : V) : f (C.π • x) = C.π • f x := by
    change f ((C.u - 1) • x) = (C.u - 1) • f x
    rw [sub_smul,one_smul,map_sub,h,sub_smul,one_smul]
  obtain ⟨n,hn⟩ := primary x
  induction n generalizing r x with
  | zero =>
    rw [pow_zero,one_smul] at hn
    rw [hn,smul_zero,map_zero,smul_zero]
  | succ n ih =>
    obtain ⟨i,t,rfl⟩ := digits r
    rw [pow_succ,mul_smul] at hn
    rw [add_smul,add_smul,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul,
      mul_comm C.π t,mul_smul,mul_smul,map_add,map_zsmul,ih t _ hn,step]


include digits primary in
theorem stable_of_root (U : AddSubgroup V) (h : ∀ x ∈ U, C.u • x ∈ U)
    (r : J) (x : V) (hx : x ∈ U) : r • x ∈ U := by
  have step (x : V) (hx : x ∈ U) : C.π • x ∈ U := by
    change (C.u - 1) • x ∈ U
    rw [sub_smul,one_smul]
    exact U.sub_mem (h _ hx) hx
  obtain ⟨n,hn⟩ := primary x
  induction n generalizing r x with
  | zero =>
    rw [pow_zero,one_smul] at hn
    rw [hn,smul_zero]
    exact U.zero_mem
  | succ n ih =>
    obtain ⟨i,t,rfl⟩ := digits r
    rw [pow_succ,mul_smul] at hn
    rw [add_smul,Int.cast_smul_eq_zsmul,mul_comm C.π t,mul_smul]
    exact U.add_mem (U.zsmul_mem hx i) (ih t _ (step _ hx) hn)

end ECPoints.Global.NorthBridge.PrimaryOrder

#print axioms ECPoints.Global.NorthBridge.PrimaryOrder.linear_of_root
#print axioms ECPoints.Global.NorthBridge.PrimaryOrder.stable_of_root
