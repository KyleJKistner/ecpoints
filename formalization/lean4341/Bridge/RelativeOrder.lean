import Bridge.ProcyclicOrderModule
import PrimitiveTower
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.TransferInstance

/-!
# Completed scalars on a primary cyclotomic module

The binomial theorem gives p dividing (ζ − 1)^N in the integral order,
also if the prime is two. This weaker divisibility suffices to extend
the order action to its completion on every p-primary module.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5800

namespace ECPoints.RelativeTwist.Completion
open Selmer KummerPreimage PrimePowerSwitch ECPoints.Global.NorthBridge

variable {J k A : Type} [CommRing J] [StarRing J] [Field k] [IsDomain J]
  {p a N : ℕ} (C : Cyclo.Data J k N) (hp : Irreducible p) (hN : N = p^(a+1))
  (prim : IsPrimitiveRoot C.u N) (size : Nat.card k = p)

include hp hN in
omit [IsDomain J] in
theorem order_divides : (p : C.order) ∣ C.uniformInOrder ^ N := by
  have hr : C.rootInOrder ^ N = 1 := by
    apply C.order.subtype_injective
    rw [map_pow,map_one]
    exact C.root
  have hp' := (Nat.irreducible_iff_nat_prime p).mp hp
  obtain ⟨w,hw⟩ :=
    (Commute.one_right C.uniformInOrder).exists_add_pow_prime_pow_eq hp' (a+1)
  rw [← hN,one_pow,show C.uniformInOrder + 1 = C.rootInOrder from sub_add_cancel _ _,hr] at hw
  refine ⟨-(C.uniformInOrder*w),?_⟩
  rw [mul_neg,← mul_assoc]
  rw [mul_one] at hw
  exact eq_neg_of_add_eq_zero_left (by
    calc
      _ = (C.uniformInOrder ^ N + 1 + p * C.uniformInOrder * w) - 1 := by abel
      _ = 0 := by rw [← hw,sub_self])

variable [AddCommGroup A] [Module C.order A]
  (tors : ∀ x : A, ∃ n : ℕ, p ^ n • x = 0)

include hp hN tors in
omit [IsDomain J] in
theorem order_primary (x : A) : ∃ n : ℕ, C.uniformInOrder ^ n • x = 0 := by
  obtain ⟨n,hn⟩ := tors x
  obtain ⟨y,hy⟩ := pow_dvd_pow_of_dvd (order_divides C hp hN) n
  exact ⟨N*n,by rw [pow_mul,hy,mul_comm,mul_smul,← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul,hn,smul_zero]⟩

variable [Finite k]
local notation "O" => powerOrder C hp hN prim size
local notation "H" => (⊤ : AddSubgroup A)

@[instance_reducible] def module : Module J A :=
  letI := PrimaryOrder.module (O) (H) (fun _ _ => trivial)
    (fun x => order_primary C hp hN tors x.val)
  (AddSubgroup.topEquiv : (H) ≃+ A).symm.module J

theorem scale (s : C.order) (x : A) :
    letI := module C hp hN prim size tors
    s.val • x = s • x := by
  let := module C hp hN prim size tors
  exact PrimaryOrder.scale_order (O) (H) (fun _ _ => trivial)
    (fun y => order_primary C hp hN tors y.val) s ⟨x,trivial⟩

theorem primary (x : A) :
    letI := module C hp hN prim size tors
    ∃ n : ℕ, C.π ^ n • x = 0 := by
  let := module C hp hN prim size tors
  obtain ⟨n,hn⟩ := order_primary C hp hN tors x
  exact ⟨n,(scale C hp hN prim size tors (C.uniformInOrder ^ n) x).trans hn⟩

end ECPoints.RelativeTwist.Completion

#print axioms ECPoints.RelativeTwist.Completion.order_divides
#print axioms ECPoints.RelativeTwist.Completion.module
#print axioms ECPoints.RelativeTwist.Completion.primary
