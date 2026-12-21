import Bridge.RelativeTuples
import LocalProjection
import PrimitiveInput

/-!
# Relative tuples and the archived primitive lattice

Let N = q p. The fibres of reduction from Fin N to Fin q have p
coordinates. Summing on these fibres is the relation defining
PrimePowerSwitch.Core. The comparison preserves both rotation and
the signed twist by the inverse of the character value.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5600
namespace ECPoints.RelativeTwist
open Function PrimePowerSwitch
open scoped Fin.CommRing Classical

variable {p q N : ℕ} [NeZero N] [NeZero q]
  (h : N = q*p)

def kernel (h : N = q*p) : AddSubgroup (Fin N) :=
  (reduceExponent (show q ∣ N from ⟨p,h⟩)).toAddMonoidHom.ker

local notation "B" => kernel h

lemma kernel_iff (i : Fin N) : i ∈ (B) ↔ q ∣ i.val := by
  change reduceExponent (show q ∣ N from ⟨p,h⟩) i = 0 ↔ _
  rw [Fin.ext_iff]
  exact Nat.dvd_iff_mod_eq_zero.symm

def kernelIndex : Fin p ≃ (B) where
  toFun j := ⟨⟨q*j.val,by rw [h]; exact Nat.mul_lt_mul_of_pos_left j.isLt (NeZero.pos q)⟩,
    (kernel_iff h _).mpr (dvd_mul_right _ _)⟩
  invFun i := ⟨i.val.val / q,(Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr
    (by rw [mul_comm,← h]; exact i.val.isLt)⟩
  left_inv j := Fin.ext (Nat.mul_div_cancel_left _ (NeZero.pos _))
  right_inv i := Subtype.ext (Fin.ext (Nat.mul_div_cancel' ((kernel_iff h _).mp i.property)))

lemma kernel_val (j : Fin p) :
    (kernelIndex h j).val = ((q*j.val : ℕ) : Fin N) := by
  apply Fin.ext
  rw [Fin.val_natCast,Nat.mod_eq_of_lt (show q*j.val < N by
    rw [h]; exact Nat.mul_lt_mul_of_pos_left j.isLt (NeZero.pos q))]
  rfl

lemma card_kernel : Fintype.card (B) = p :=
  (Fintype.card_congr (kernelIndex h)).symm.trans (Fintype.card_fin _)

variable (A : Type) [AddCommGroup A]

theorem trace_eq (x : Fin N → A) (i : Fin N) :
    trace (B) x i = rel p q (PrimePowerSwitch.shift N A) x i := by
  rw [rel_apply,trace,← Equiv.sum_comp (kernelIndex h) (fun b : B => x (i+b.val))]
  simp only [kernel_val]

theorem lattice_eq : normZero (B) A = primitiveTuples p q N A := by
  apply AddSubgroup.ext
  intro x
  change (∀ i, trace (B) x i = 0) ↔ rel p q (PrimePowerSwitch.shift N A) x = 0
  rw [funext_iff]
  simp only [trace_eq,Pi.zero_apply]

def primitiveEquiv : Core p q N A ≃+ Tuples (B) A :=
  AddEquiv.addSubgroupCongr (lattice_eq h A).symm

theorem primitive_val (x : Core p q N A) : (primitiveEquiv h A x).val = x.val := rfl

theorem primitive_spin (x : Core p q N A) :
    primitiveEquiv h A (spin p q N A x) = translate (B) 1 (primitiveEquiv h A x) := rfl


open Selmer Selmer.KummerPreimage Selmer.SwitchRing.Frame.Arithmetic

section Signed
variable {J k Y : Type} [CommRing J] [StarRing J] [Field k] [Finite k]
  [IsDomain J] [AddCommGroup Y] {Γ : Type} {R : Type*} [Group Γ] [CommRing R]
  {a : ℕ} [NeZero p] (C : Cyclo.Data J k N) {ρ : R →+* k}
  {H : Γ →* AddMonoid.End Y} {F : Γ → Filter Γ} (D₀ : TateData p ρ H F)
  (hN : N = p^(a+1)) (prim : IsPrimitiveRoot C.u N) (complete : Complete C.π)
  [Module C.order (Core p (p^a) N Y)]
  (rot : ∀ x : Core p (p^a) N Y, C.rootInOrder • x = spin p (p^a) N Y x)
  (χ : Additive Γ →+ Fin N)
local notation "h₀" => length_eq hN

theorem primitive_action (g : Γ) (x : Core p (p^a) N Y) :
    primitiveEquiv (h₀) Y (PrimePowerSwitch.pointTwist (plain C D₀ hN prim complete rot) χ g x) =
      action (kernel (h₀)) H χ g (primitiveEquiv (h₀) Y x) := by
  apply Subtype.ext
  funext i
  rw [primitive_val,action_apply,primitive_val]
  exact signed_coordinate C D₀ hN prim complete rot χ g x i

end Signed
end ECPoints.RelativeTwist

#print axioms ECPoints.RelativeTwist.card_kernel
#print axioms ECPoints.RelativeTwist.lattice_eq
#print axioms ECPoints.RelativeTwist.primitive_action
