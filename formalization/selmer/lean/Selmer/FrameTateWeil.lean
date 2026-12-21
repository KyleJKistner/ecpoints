import Selmer.FrameTate

/-!
# Integral pairing from compatible finite Weil forms

Each finite form is additive on the p-power kernel in both variables.
The compatibility tests use multiplication by p on points and ordinary
reduction on values. Completing the values, and then using integer
representatives, gives an integral bilinear form with the chosen
multiplier. Only the first finite form needs a nonvanishing test.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic.TateData
open KummerPreimage

section Ring
variable (p : ℕ) (R : Type*) [CommRing R]

abbrev coeff (n : ℕ) := R ⧸ Ideal.span ({(p : R)^n} : Set R)

def proj (n : ℕ) : R →+* coeff p R n := Ideal.Quotient.mk _

def lower (n : ℕ) : coeff p R (n+1) →+* coeff p R n :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
    (pow_dvd_pow (p : R) (Nat.le_succ n)))

theorem lower_proj (n : ℕ) (x : R) :
    lower p R n (proj p R (n+1) x) = proj p R n x :=
  Ideal.Quotient.factor_mk _ _

theorem proj_eq (n : ℕ) (x y : R) : proj p R n x = proj p R n y ↔ (p : R)^n ∣ x-y := by
  rw [← sub_eq_zero,← map_sub]
  exact Ideal.Quotient.eq_zero_iff_dvd _ _

end Ring

variable {Γ E R k : Type*} [Group Γ] [AddCommGroup E] [CommRing R] [Field k] [Finite k]
  {p : ℕ} {ρ : R →+* k} {H : Γ →* AddMonoid.End E} {N : Γ → Filter Γ}
  (D : TateData p ρ H N)

include D in
omit [Finite k] in
theorem all_proj {x y : R} (h : ∀ n, proj p R n x = proj p R n y) : x = y := by
  apply sub_eq_zero.mp
  apply D.uniform.separated ρ ((D.ker _).mpr (dvd_refl _))
  exact fun n => (proj_eq p R n x y).mp (h n)

include D in
omit [Finite k] in
theorem lift_system (z : ∀ n, coeff p R n) (next : ∀ n, lower p R n (z (n+1)) = z n) :
    ∃ x : R, ∀ n, proj p R n x = z n := by
  choose r hr using fun n => (show ∃ t, proj p R n t = z n from
    Ideal.Quotient.mk_surjective _)
  have step (n : ℕ) : (p : R)^n ∣ r (n+1) - r n := by
    rw [← proj_eq,← lower_proj,hr,hr,next]
  obtain ⟨x,h⟩ := D.complete r step
  exact ⟨x,fun n => ((proj_eq p R n _ _).mpr (h n)).trans (hr n)⟩

abbrev torsion (n : ℕ) := ↥(D.tower.φ ^ n).ker

def coord (n : ℕ) : D.T →+ D.torsion n where
  toFun x := ⟨D.tower.t n x,D.tower.killed n x⟩
  map_add' x y := Subtype.ext (map_add _ x y)
  map_zero' := Subtype.ext (map_zero _)

theorem coord_onto (n : ℕ) : Function.Surjective (D.coord n) := by
  intro x
  obtain ⟨y,h⟩ := D.tower.onto_torsion n x.val x.property
  exact ⟨y,Subtype.ext h⟩

def descend (n : ℕ) (x : D.torsion (n+1)) : D.torsion n :=
  ⟨D.tower.φ x.val,by
    have h : (D.tower.φ ^ (n+1)) x.val = 0 := x.property
    exact (congrArg (fun f : AddMonoid.End E => f x.val) (pow_succ D.tower.φ n)).symm.trans h⟩

theorem descend_coord (n : ℕ) (x : D.T) :
    D.descend n (D.coord (n+1) x) = D.coord n x :=
  Subtype.ext (D.tower.step n x)

def translate (n : ℕ) (g : Γ) (x : D.torsion n) : D.torsion n :=
  ⟨H g x.val,by
    obtain ⟨y,rfl⟩ := D.coord_onto n x
    change (D.tower.φ ^ n) (H g (D.tower.t n y)) = 0
    rw [← D.tower.act]
    exact D.tower.killed n _⟩

theorem coord_translate (n : ℕ) (g : Γ) (x : D.T) :
    D.coord n (D.action g x) = D.translate n g (D.coord n x) :=
  Subtype.ext (D.tower.act n g x)

theorem coord_smul (n : ℕ) (r : R) (x : D.T) :
    D.coord n (r • x) = D.O.approx n r • D.coord n x :=
  Subtype.ext (D.O.scalar_apply n r x)

theorem approx_proj (n : ℕ) (r : R) :
    (D.O.approx n r : coeff p R n) = proj p R n r := by
  rw [← map_intCast (proj p R n)]
  exact ((proj_eq p R n _ _).mpr (D.O.approx_spec n r)).symm

structure WeilLevels (d : Γ →* R) where
  pair : ∀ n, D.torsion n →+ D.torsion n →+ coeff p R n
  alt : ∀ n x, pair n x x = 0
  first : ∃ x y, pair 1 x y ≠ 0
  step : ∀ n x y, lower p R n (pair (n+1) x y) = pair n (D.descend n x) (D.descend n y)
  equiv : ∀ n g x y, pair n (D.translate n g x) (D.translate n g y) =
    proj p R n (d g) * pair n x y

namespace WeilLevels

variable {D} {d : Γ →* R} (P : D.WeilLevels d)

theorem lift (x y : D.T) :
    ∃ v : R, ∀ n, proj p R n v = P.pair n (D.coord n x) (D.coord n y) := by
  apply D.lift_system
  intro n
  rw [P.step,D.descend_coord,D.descend_coord]

def value (x y : D.T) := (P.lift x y).choose

theorem reduce (x y : D.T) (n : ℕ) :
    proj p R n (P.value x y) = P.pair n (D.coord n x) (D.coord n y) :=
  (P.lift x y).choose_spec n

theorem skew (x y : D.T) : P.value x y = -P.value y x := by
  apply D.all_proj
  intro n
  have h := P.alt n (D.coord n x + D.coord n y)
  rw [map_add (P.pair n),AddMonoidHom.add_apply,map_add,map_add,P.alt,P.alt,zero_add,add_zero] at h
  rw [map_neg,P.reduce,P.reduce]
  exact eq_neg_of_add_eq_zero_right ((add_comm _ _).trans h)

theorem add_right (x y z : D.T) : P.value x (y + z) = P.value x y + P.value x z := by
  apply D.all_proj
  intro n
  rw [map_add,P.reduce,P.reduce,P.reduce,map_add,map_add]

theorem smul_right (r : R) (x y : D.T) : P.value x (r • y) = r • P.value x y := by
  apply D.all_proj
  intro n
  rw [smul_eq_mul,map_mul,P.reduce,P.reduce,D.coord_smul,map_zsmul,
    zsmul_eq_mul,D.approx_proj]

def integral : D.T →ₗ[R] D.T →ₗ[R] R :=
  LinearMap.mk₂ R P.value
    (fun x y z => by rw [P.skew,P.add_right,neg_add,P.skew x,P.skew y])
    (fun r x y => by rw [P.skew,P.smul_right,P.skew x,smul_neg])
    P.add_right P.smul_right

theorem integral_reduce (x y : D.T) (n : ℕ) :
    proj p R n (P.integral x y) = P.pair n (D.coord n x) (D.coord n y) :=
  P.reduce x y n

theorem alternating (x : D.T) : P.integral x x = 0 := by
  apply D.all_proj
  intro n
  rw [P.integral_reduce,P.alt,map_zero]

theorem nonzero : ∃ x y, P.integral x y ≠ 0 := by
  obtain ⟨u,v,ne⟩ := P.first
  obtain ⟨x,rfl⟩ := D.coord_onto 1 u
  obtain ⟨y,rfl⟩ := D.coord_onto 1 v
  exact ⟨x,y,fun h => ne (by rw [← P.integral_reduce,h,map_zero])⟩

theorem equivariant (g : Γ) (x y : D.T) :
    P.integral (D.action g x) (D.action g y) = d g * P.integral x y := by
  apply D.all_proj
  intro n
  rw [map_mul,P.integral_reduce,P.integral_reduce,D.coord_translate,D.coord_translate,P.equiv]

theorem unique (Q : D.T →ₗ[R] D.T →ₗ[R] R)
    (h : ∀ x y n, proj p R n (Q x y) = P.pair n (D.coord n x) (D.coord n y)) :
    Q = P.integral := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => D.all_proj ?_
  exact fun n => (h x y n).trans (P.integral_reduce x y n).symm

end WeilLevels
end Selmer.SwitchRing.Frame.Arithmetic.TateData

#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.WeilLevels.integral
#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.WeilLevels.alternating
#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.WeilLevels.nonzero
#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.WeilLevels.equivariant
#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.WeilLevels.unique
