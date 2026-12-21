import Bridge.Cyclotomic

/-!
# A concrete choice with no field or coefficient assumptions
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace ECPoints.Coef

open Selmer Selmer.KummerPreimage

theorem domain {A : Type} [CommRing A] [StarRing A] {p n : ℕ} [Fact p.Prime]
    (C : Cyclo.Data A (ZMod p) n) : IsDomain A := by
  have cancel (x y z : A) (hx : x ≠ 0) (h : x * y = x * z) : y = z := by
    obtain ⟨m,u,rfl⟩ := C.uniformizer.factor x hx
    rw [mul_assoc,mul_assoc] at h
    exact u.isUnit.mul_right_inj.mp (C.cancel m h)
  exact {
    toNontrivial := C.ρ.domain_nontrivial
    mul_left_cancel_of_ne_zero := by intro a h b c e; exact cancel _ _ _ h e
    mul_right_cancel_of_ne_zero := by
      intro a h b c e
      exact cancel _ _ _ h ((mul_comm _ _).trans (e.trans (mul_comm _ _))) }

structure Model (p n : ℕ) [Fact p.Prime] where
  A : Type
  [comm : CommRing A]
  [invol : StarRing A]
  C : Cyclo.Data A (ZMod p) n
  primitive : IsPrimitiveRoot C.u n
  complete : Complete C.π

attribute [instance] Model.comm Model.invol

instance {p n : ℕ} [Fact p.Prime] (M : Model p n) : IsDomain M.A := domain M.C

def standard (p k : ℕ) [Fact p.Prime] : Model p (p^(k+1)) := by
  let K := CyclotomicField (p^(k+1)) ℚ
  let : IsCyclotomicExtension {p^(k+1)} ℚ K :=
    CyclotomicField.isCyclotomicExtension _ _
  letI := involution (p^(k+1)) K
  exact {
    A := ring (p^(k+1)) K
    C := coefficients p k K
    primitive := primitive p k K
    complete := converges p k K }

def prime (p : ℕ) [Fact p.Prime] : Model p p := by
  simpa only [Nat.zero_add,pow_one] using standard p 0

end ECPoints.Coef
#print axioms ECPoints.Coef.standard
#print axioms ECPoints.Coef.prime
