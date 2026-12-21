import PrimitiveFrame

/-!
# The ordinary coefficient map and Weil multiplier

This adapts FrameCoefficient and FrameFixed, preserving the ordinary
prime p while replacing the ramification index by φ(nS).
-/
set_option autoImplicit false
noncomputable section
namespace ECPoints.PrimePowerSwitch

open Selmer Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
  Selmer.SwitchRing.Frame.Arithmetic.TateData Selmer.KummerPreimage Primitive

section Coefficients
variable {Γ E R J k : Type*} [Group Γ] [AddCommGroup E] [CommRing R]
  [CommRing J] [StarRing J] [Field k] [Finite k] {p nS : ℕ} {ρ : R →+* k}
  {H : Γ →* AddMonoid.End E} {N : Γ → Filter Γ}
  (D : TateData p ρ H N) (C : Cyclo.Data J k nS) (complete : Complete C.π)

include D in
omit [Finite k] in
theorem pi_divides_p : C.π ∣ (p : J) :=
  (C.kernel _).mp (by rw [map_natCast,D.char])

include D in
theorem move_integer (n : ℕ) (z : ℤ) (hz : (p : R)^n ∣ (z : R)) :
    C.π^n ∣ (z : J) := by
  have dvd : (p : ℤ)^n ∣ z := D.O.reflect n z hz
  have h := map_dvd (Int.castRingHom J) dvd
  rw [map_pow,map_natCast] at h
  exact dvd_trans (pow_dvd_pow_of_dvd (pi_divides_p D C) n) h

theorem move_approx (n : ℕ) (x : R) (i : ℤ)
    (h : (p : R)^n ∣ x-(i : R)) :
    C.π^n ∣ (D.O.approx n x : J) - (i : J) := by
  rw [← Int.cast_sub]
  apply move_integer D C
  rw [Int.cast_sub]
  have a : (p : R)^n ∣ x - (D.O.approx n x : R) := D.O.approx_spec n x
  have e := dvd_sub h a
  rwa [sub_sub_sub_cancel_left] at e

include complete in
theorem approx_limit (x : R) :
    ∃ y : J, ∀ n, C.π^n ∣ y - (D.O.approx n x : J) := by
  apply complete (fun n => (D.O.approx n x : J))
  intro n
  have h : (p : R)^n ∣ x - (D.O.approx (n+1) x : R) :=
    dvd_trans (pow_dvd_pow _ (Nat.le_succ n)) (D.O.approx_spec (n+1) x)
  exact (dvd_neg.mp (by rw [neg_sub]; exact move_approx D C n x _ h))

def coeffImage (x : R) : J := (approx_limit D C complete x).choose

theorem image_int (n : ℕ) (x : R) (i : ℤ) (h : proj p R n x = (i : TateData.coeff p R n)) :
    C.fJ n (coeffImage D C complete x) = (i : C.R n) := by
  rw [← map_intCast (proj p R n)] at h
  rw [← map_intCast (C.fJ n)]
  apply (C.eq n _ _).mpr
  have e := move_approx D C n x i ((proj_eq p R n _ _).mp h)
  have a : C.π^n ∣ coeffImage D C complete x - (D.O.approx n x : J) :=
    (approx_limit D C complete x).choose_spec n
  simpa only [sub_add_sub_cancel] using dvd_add a e

omit [Finite k] in
theorem coeff_ext {x y : J} (h : ∀ n, C.fJ n x = C.fJ n y) : x = y :=
  sub_eq_zero.mp (C.uniformizer.separated C.ρ C.pi_zero _
    (fun n => (C.eq n _ _).mp (h n)))

include D in
theorem approx_int (x : R) (n : ℕ) : ∃ i : ℤ, proj p R n x = (i : TateData.coeff p R n) :=
  ⟨D.O.approx n x,(D.approx_proj n x).symm⟩

def coefficient : R →+* J where
  toFun := coeffImage D C complete
  map_zero' := by
    apply coeff_ext C
    intro n
    simpa only [Int.cast_zero,map_zero] using
      image_int D C complete n 0 0 (by rw [map_zero,Int.cast_zero])
  map_one' := by
    apply coeff_ext C
    intro n
    simpa only [Int.cast_one,map_one] using
      image_int D C complete n 1 1 (by rw [map_one,Int.cast_one])
  map_add' x y := by
    apply coeff_ext C
    intro n
    obtain ⟨i,hi⟩ := approx_int D x n
    obtain ⟨j,hj⟩ := approx_int D y n
    rw [map_add,image_int D C complete n x i hi,image_int D C complete n y j hj,
      ← Int.cast_add]
    apply image_int D C complete
    rw [map_add,hi,hj,Int.cast_add]
  map_mul' x y := by
    apply coeff_ext C
    intro n
    obtain ⟨i,hi⟩ := approx_int D x n
    obtain ⟨j,hj⟩ := approx_int D y n
    rw [map_mul,image_int D C complete n x i hi,image_int D C complete n y j hj,
      ← Int.cast_mul]
    apply image_int D C complete
    rw [map_mul,hi,hj,Int.cast_mul]

theorem coefficient_unique (f : R →+* J) : f = coefficient D C complete := by
  apply RingHom.ext
  intro x
  apply coeff_ext C
  intro n
  obtain ⟨i,hi⟩ := approx_int D x n
  refine Eq.trans ?_ (image_int D C complete n x i hi).symm
  rw [← map_intCast (proj p R n)] at hi
  rw [← map_intCast (C.fJ n)]
  apply (C.eq n _ _).mpr
  have h := map_dvd f ((proj_eq p R n _ _).mp hi)
  rw [map_pow,map_natCast,map_sub,map_intCast] at h
  exact dvd_trans (pow_dvd_pow_of_dvd (pi_divides_p D C) n) h


end Coefficients

section Multiplier
variable {J k : Type} [CommRing J] [StarRing J] [Field k] [Finite k]
  {p exp nS : ℕ} (C : Cyclo.Data J k nS)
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
    obtain ⟨b,hb⟩ := (C.kernel _).mp (show C.ρ (p : J) = 0 by rw [map_natCast,D.char])
    refine ⟨b*a,?_⟩
    rw [map_add,map_mul,map_intCast,map_natCast,star_add,star_intCast,star_mul,star_natCast,
      add_sub_add_left_eq_sub,mul_comm (star (f t)),← mul_sub,ha,hb,pow_succ]
    ac_rfl

include C D in
theorem residue_f (x : R) : C.ρ (f x) = ρ x := by
  obtain ⟨i,t,rfl⟩ := D.digits x
  simp only [map_add,map_intCast,map_mul,map_natCast,D.char,zero_mul]

variable [IsDomain J] (hS : nS = p^(exp+1)) (primitive : IsPrimitiveRoot C.u nS) (r : ℕ)
include D hS primitive in
omit [Finite k] in
theorem proj_map {x y : R} (h : proj p R r x = proj p R r y) :
    C.fJ (nS.totient*r) (f x) = C.fJ (nS.totient*r) (f y) := by
  rw [← sub_eq_zero,← map_sub,← map_sub,ker_p C D.prime hS primitive]
  obtain ⟨a,ha⟩ := (proj_eq p R r x y).mp h
  exact ⟨f a,by rw [ha,map_mul,map_pow,map_natCast]⟩

def ordinary (x : R) : ZMod (p^r) := (D.O.approx r x : ℤ)

theorem ordinary_scalar (x : R) :
    scalarAt C D.prime hS primitive r (ordinary D r x) = C.fJ (nS.totient*r) (f x) := by
  rw [ordinary,map_intCast]
  have h := D.approx_proj r x
  rw [← map_intCast (proj p R r)] at h
  simpa only [map_intCast] using proj_map C D f hS primitive r h

def multiplier (d : Γ →* R) : Γ →* ZMod (p^r) where
  toFun g := ordinary D r (d g)
  map_one' := by
    apply scalar_injective C D.prime hS primitive r
    rw [ordinary_scalar C D f hS primitive,map_one,map_one,map_one,map_one]
  map_mul' g h := by
    apply scalar_injective C D.prime hS primitive r
    rw [map_mul (scalarAt C D.prime hS primitive r),ordinary_scalar C D f hS primitive,ordinary_scalar C D f hS primitive,ordinary_scalar C D f hS primitive,
      map_mul,map_mul,map_mul]

variable (d : Γ →* R)
theorem multiplier_reduce {m : ℕ} (bound : m ≤ nS.totient*r) (g : Γ) :
    traceScalar C D.prime hS primitive bound (multiplier C D f hS primitive r d g) =
      C.fJ m ((f.toMonoidHom.comp d) g) := by
  change C.down bound (scalarAt C D.prime hS primitive r (ordinary D r (d g))) = _
  rw [ordinary_scalar C D f hS primitive,C.down_apply]
  rfl

theorem multiplier_lc (h : LC₁ N (fun g => proj p R r (d g))) :
    LC₁ N (multiplier C D f hS primitive r d) := by
  intro g
  refine (h g).mono fun g' hg => ?_
  apply scalar_injective C D.prime hS primitive r
  change scalarAt C D.prime hS primitive r (ordinary D r (d g')) = scalarAt C D.prime hS primitive r (ordinary D r (d g))
  rw [ordinary_scalar C D f hS primitive,ordinary_scalar C D f hS primitive]
  exact proj_map C D f hS primitive r hg


end Multiplier

end ECPoints.PrimePowerSwitch
