import Selmer.FrameTateWeil
import Selmer.FrameInput

/-!
# Scalar reduction on the ordinary coefficient ring

The order of ramification controls the precision needed for the multiplier.
Integer approximation forces invariance under the involution and constructs
the character over the cyclic scalar ring from the integral multiplier.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic.TateData
open KummerPreimage Primitive
variable {J k : Type} [CommRing J] [StarRing J] [Field k] [Finite k]
  {p : ℕ} (C : Cyclo.Data J k p)
  {Γ R E : Type*} [Group Γ] [AddCommGroup E] [CommRing R] {ρ : R →+* k}
  {H : Γ →* AddMonoid.End E} {N : Γ → Filter Γ} (D : TateData p ρ H N)
  (f : R →+* J)

include C D in
theorem star_fixed (x : R) : star (f x) = f x := by
  apply sub_eq_zero.mp
  refine C.uniformizer.separated C.ρ C.pi_zero _ ?_
  intro n
  induction n generalizing x with
  | zero => exact ⟨_,by rw [pow_zero,one_mul]⟩
  | succ n ih =>
    obtain ⟨i,t,rfl⟩ := D.digits x
    obtain ⟨a,ha⟩ := ih t
    obtain ⟨b,hb⟩ := (C.kernel _).mp (show C.ρ (p : J) = 0 by rw [map_natCast,C.char])
    refine ⟨b*a,?_⟩
    rw [map_add,map_mul,map_intCast,map_natCast,star_add,star_intCast,star_mul,star_natCast,
      add_sub_add_left_eq_sub,mul_comm (star (f t)),← mul_sub,ha,hb,pow_succ]
    ac_rfl

include C D in
theorem residue_f (x : R) : C.ρ (f x) = ρ x := by
  obtain ⟨i,t,rfl⟩ := D.digits x
  simp only [map_add,map_intCast,map_mul,map_natCast,C.char,zero_mul]

variable (r : ℕ)
include D in
omit [Finite k] in
theorem proj_map {x y : R} (h : proj p R r x = proj p R r y) :
    C.fJ ((p-1)*r) (f x) = C.fJ ((p-1)*r) (f y) := by
  rw [← sub_eq_zero,← map_sub,← map_sub,C.ker_p D.prime]
  obtain ⟨a,ha⟩ := (proj_eq p R r x y).mp h
  exact ⟨f a,by rw [ha,map_mul,map_pow,map_natCast]⟩

def ordinary (x : R) : ZMod (p^r) := (D.O.approx r x : ℤ)

theorem ordinary_scalar (x : R) :
    C.scalar D.prime r (D.ordinary r x) = C.fJ ((p-1)*r) (f x) := by
  rw [ordinary,map_intCast]
  have h := D.approx_proj r x
  rw [← map_intCast (proj p R r)] at h
  simpa only [map_intCast] using D.proj_map C f r h

def multiplier (d : Γ →* R) : Γ →* ZMod (p^r) where
  toFun g := D.ordinary r (d g)
  map_one' := by
    apply C.scalar_injective D.prime r
    rw [D.ordinary_scalar C f,map_one,map_one,map_one,map_one]
  map_mul' g h := by
    apply C.scalar_injective D.prime r
    rw [map_mul (C.scalar D.prime r),D.ordinary_scalar C f,D.ordinary_scalar C f,D.ordinary_scalar C f,
      map_mul,map_mul,map_mul]

variable (d : Γ →* R)
theorem multiplier_reduce {m : ℕ} (bound : m ≤ (p-1)*r) (g : Γ) :
    Frame.coeff C D.prime bound (D.multiplier C f r d g) =
      C.fJ m ((f.toMonoidHom.comp d) g) := by
  change C.down bound (C.scalar D.prime r (D.ordinary r (d g))) = _
  rw [D.ordinary_scalar C f,C.down_apply]
  rfl

theorem multiplier_lc (h : LC₁ N (fun g => proj p R r (d g))) :
    LC₁ N (D.multiplier C f r d) := by
  intro g
  refine (h g).mono fun g' hg => ?_
  apply C.scalar_injective D.prime r
  change C.scalar D.prime r (D.ordinary r (d g')) = C.scalar D.prime r (D.ordinary r (d g))
  rw [D.ordinary_scalar C f,D.ordinary_scalar C f]
  exact D.proj_map C f r hg

end Selmer.SwitchRing.Frame.Arithmetic.TateData

#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.star_fixed
#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.residue_f
#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.multiplier_reduce
#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.multiplier_lc
