import Selmer.FrameTateWeil
import Selmer.CycloRamification

/-!
# The coefficient map from the ordinary to the cyclotomic ring

Integer approximants to an ordinary scalar define a Cauchy sequence
in the cyclotomic ring. At every precision any representative gives
the same value. This constructs the ring homomorphism and proves that
every ring homomorphism between these rings agrees with it, without
a separate continuity hypothesis.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic.TateData
open KummerPreimage

variable {Γ E R J k : Type*} [Group Γ] [AddCommGroup E] [CommRing R]
  [CommRing J] [StarRing J] [Field k] [Finite k] {p : ℕ} {ρ : R →+* k}
  {H : Γ →* AddMonoid.End E} {N : Γ → Filter Γ}
  (D : TateData p ρ H N) (C : Cyclo.Data J k p) (complete : Complete C.π)

omit [Finite k] in
theorem pi_divides_p : C.π ∣ (p : J) :=
  (C.kernel _).mp (by rw [map_natCast,C.char])

include D in
theorem move_integer (n : ℕ) (z : ℤ) (hz : (p : R)^n ∣ (z : R)) :
    C.π^n ∣ (z : J) := by
  have dvd : (p : ℤ)^n ∣ z := D.O.reflect n z hz
  have h := map_dvd (Int.castRingHom J) dvd
  rw [map_pow,map_natCast] at h
  exact dvd_trans (pow_dvd_pow_of_dvd (pi_divides_p C) n) h

theorem move_approx (n : ℕ) (x : R) (i : ℤ)
    (h : (p : R)^n ∣ x-(i : R)) :
    C.π^n ∣ (D.O.approx n x : J) - (i : J) := by
  rw [← Int.cast_sub]
  apply D.move_integer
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
  exact (dvd_neg.mp (by rw [neg_sub]; exact D.move_approx C n x _ h))

def image (x : R) : J := (D.approx_limit C complete x).choose

theorem image_int (n : ℕ) (x : R) (i : ℤ) (h : proj p R n x = (i : coeff p R n)) :
    C.fJ n (D.image C complete x) = (i : C.R n) := by
  rw [← map_intCast (proj p R n)] at h
  rw [← map_intCast (C.fJ n)]
  apply (C.eq n _ _).mpr
  have e := D.move_approx C n x i ((proj_eq p R n _ _).mp h)
  have a : C.π^n ∣ D.image C complete x - (D.O.approx n x : J) :=
    (D.approx_limit C complete x).choose_spec n
  simpa only [sub_add_sub_cancel] using dvd_add a e

omit [Finite k] in
theorem coeff_ext {x y : J} (h : ∀ n, C.fJ n x = C.fJ n y) : x = y :=
  sub_eq_zero.mp (C.uniformizer.separated C.ρ C.pi_zero _
    (fun n => (C.eq n _ _).mp (h n)))

include D in
theorem approx_int (x : R) (n : ℕ) : ∃ i : ℤ, proj p R n x = (i : coeff p R n) :=
  ⟨D.O.approx n x,(D.approx_proj n x).symm⟩

def coefficient : R →+* J where
  toFun := D.image C complete
  map_zero' := by
    apply coeff_ext C
    intro n
    simpa only [Int.cast_zero,map_zero] using
      D.image_int C complete n 0 0 (by rw [map_zero,Int.cast_zero])
  map_one' := by
    apply coeff_ext C
    intro n
    simpa only [Int.cast_one,map_one] using
      D.image_int C complete n 1 1 (by rw [map_one,Int.cast_one])
  map_add' x y := by
    apply coeff_ext C
    intro n
    obtain ⟨i,hi⟩ := D.approx_int x n
    obtain ⟨j,hj⟩ := D.approx_int y n
    rw [map_add,D.image_int C complete n x i hi,D.image_int C complete n y j hj,
      ← Int.cast_add]
    apply D.image_int
    rw [map_add,hi,hj,Int.cast_add]
  map_mul' x y := by
    apply coeff_ext C
    intro n
    obtain ⟨i,hi⟩ := D.approx_int x n
    obtain ⟨j,hj⟩ := D.approx_int y n
    rw [map_mul,D.image_int C complete n x i hi,D.image_int C complete n y j hj,
      ← Int.cast_mul]
    apply D.image_int
    rw [map_mul,hi,hj,Int.cast_mul]

theorem coefficient_unique (f : R →+* J) : f = D.coefficient C complete := by
  apply RingHom.ext
  intro x
  apply coeff_ext C
  intro n
  obtain ⟨i,hi⟩ := D.approx_int x n
  refine Eq.trans ?_ (D.image_int C complete n x i hi).symm
  rw [← map_intCast (proj p R n)] at hi
  rw [← map_intCast (C.fJ n)]
  apply (C.eq n _ _).mpr
  have h := map_dvd f ((proj_eq p R n _ _).mp hi)
  rw [map_pow,map_natCast,map_sub,map_intCast] at h
  exact dvd_trans (pow_dvd_pow_of_dvd (pi_divides_p C) n) h

theorem coefficient_injective : Function.Injective (D.coefficient C complete) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  by_contra ne
  obtain ⟨a,u,rfl⟩ := D.uniform.factor x ne
  rw [map_mul,map_pow,map_natCast] at h
  have nz := (C.ramification_power D.prime a).ne_zero_iff.mp (C.nonzero _)
  exact nz ((u.isUnit.map (D.coefficient C complete)).mul_left_eq_zero.mp h)

theorem coefficient_precision (n : ℕ) (x : R) :
    C.fJ ((p-1)*n) (D.coefficient C complete x) = 0 ↔ (p : R)^n ∣ x := by
  constructor
  · intro h
    by_cases hx : x = 0
    · rw [hx]; exact dvd_zero _
    obtain ⟨a,u,rfl⟩ := D.uniform.factor x hx
    rw [map_mul,map_pow,map_natCast,C.ker] at h
    have div : C.π ^ ((p-1)*n) ∣ C.π ^ ((p-1)*a) :=
      (C.ramification_power D.prime a).dvd_iff_dvd_right.mpr
        ((associated_mul_unit_left _ _ (u.isUnit.map (D.coefficient C complete))).dvd_iff_dvd_right.mp h)
    have h₁ := (C.power_dvd _ _).mp div
    have pos : 0 < p-1 := by
      have ne := D.prime.ne_zero
      have one : p ≠ 1 := fun e => D.prime.not_isUnit (Nat.isUnit_iff.mpr e)
      omega
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_of_mul_le_mul_left h₁ pos)) _
  · intro h
    rw [C.ker_p D.prime]
    simpa only [map_pow,map_natCast] using map_dvd (D.coefficient C complete) h

end Selmer.SwitchRing.Frame.Arithmetic.TateData
#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.coefficient
#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.coefficient_unique
#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.coefficient_injective
#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.coefficient_precision
