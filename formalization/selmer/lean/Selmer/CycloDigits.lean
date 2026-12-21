import Selmer.CycloQuotient
import Selmer.GeoTower

/-!
# Digits and changes of cyclotomic precision

One residue digit and a class at precision m give a bijective
parametrization of the quotient at m+1. The inverse is unique by
cancellation in J. No completeness hypothesis is needed.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Cyclo.Data

variable {J k : Type*} [CommRing J] [StarRing J] [Field k] {p : ℕ} (A : Data J k p)

instance : Subsingleton (A.R 0) where
  allEq x y := by
    obtain ⟨a,rfl⟩ := A.onto 0 x
    obtain ⟨b,rfl⟩ := A.onto 0 y
    rw [A.eq,pow_zero]
    exact one_dvd _

def lift (a : k) : J := (A.surj a).choose

@[simp] theorem lift_spec (a : k) : A.ρ (A.lift a) = a := (A.surj a).choose_spec

def rep (m : ℕ) (x : A.R m) : J := (A.onto m x).choose

@[simp] theorem rep_spec (m : ℕ) (x : A.R m) : A.fJ m (A.rep m x) = x :=
  (A.onto m x).choose_spec

theorem carry_iff (m : ℕ) (x y : J) :
    A.fJ (m+1) (A.π * x) = A.fJ (m+1) (A.π * y) ↔ A.fJ m x = A.fJ m y := by
  rw [A.eq,A.eq,← mul_sub,pow_succ']
  constructor
  · rintro ⟨z,hz⟩
    rw [mul_assoc] at hz
    exact ⟨z,A.uniformizer.regular hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,by rw [hz,mul_assoc]⟩

def prepend (m : ℕ) (x : k × A.R m) : A.R (m+1) :=
  A.fJ (m+1) (A.lift x.1 + A.π * A.rep m x.2)

theorem first (m : ℕ) (x : k × A.R m) :
    A.residue (Nat.succ_pos m) (A.prepend m x) = x.1 := by
  rw [prepend,residue_apply,map_add,map_mul,A.pi_zero,zero_mul,add_zero,lift_spec]

theorem prepend_bijective (m : ℕ) : Function.Bijective (A.prepend m) := by
  constructor
  · rintro ⟨a,x⟩ ⟨b,y⟩ h
    have e := congrArg (A.residue (Nat.succ_pos m)) h
    rw [first,first] at e
    change a = b at e
    subst b
    change A.fJ (m+1) (A.lift a + A.π * A.rep m x) =
      A.fJ (m+1) (A.lift a + A.π * A.rep m y) at h
    rw [map_add,map_add,add_right_inj,A.carry_iff,A.rep_spec,A.rep_spec] at h
    exact Prod.ext rfl h
  · intro z
    obtain ⟨x,rfl⟩ := A.onto (m+1) z
    obtain ⟨y,hy⟩ := (A.kernel (x - A.lift (A.ρ x))).mp (by rw [map_sub,lift_spec,sub_self])
    refine ⟨(A.ρ x,A.fJ m y),?_⟩
    change A.fJ (m+1) (A.lift (A.ρ x) + A.π * A.rep m (A.fJ m y)) = A.fJ (m+1) x
    rw [map_add,(A.carry_iff m _ y).mpr (A.rep_spec m _),← map_add,← hy,add_sub_cancel]

def digitEquiv (m : ℕ) : k × A.R m ≃ A.R (m+1) :=
  Equiv.ofBijective _ (A.prepend_bijective m)

instance [Finite k] (m : ℕ) : Finite (A.R m) := by
  induction m with
  | zero => infer_instance
  | succ m ih =>
    letI := ih
    exact Finite.of_equiv _ (A.digitEquiv m)

theorem card (m : ℕ) : Nat.card (A.R m) = Nat.card k ^ m := by
  induction m with
  | zero => rw [pow_zero,Nat.card_unique]
  | succ m ih => rw [← Nat.card_congr (A.digitEquiv m),Nat.card_prod,ih,pow_succ']

variable {m n : ℕ} (le : n ≤ m)

def down : A.R m →+* A.R n :=
  Ideal.Quotient.lift _ (A.fJ n) (fun x hx =>
    (A.ker n x).mpr (dvd_trans (pow_dvd_pow A.π le) (Ideal.mem_span_singleton.mp hx)))

@[simp] theorem down_apply (x : J) : A.down le (A.fJ m x) = A.fJ n x := rfl

theorem down_onto : Function.Surjective (A.down le) := by
  intro x
  obtain ⟨t,rfl⟩ := A.onto n x
  exact ⟨A.fJ m t,rfl⟩

theorem down_star (x : A.R m) : A.down le (star x) = star (A.down le x) := by
  obtain ⟨t,rfl⟩ := A.onto m x
  rfl

theorem down_ker (x : A.R m) : A.down le x = 0 ↔ A.fJ m A.π ^ n ∣ x := by
  constructor
  · obtain ⟨t,rfl⟩ := A.onto m x
    intro h
    rw [← map_pow]
    exact map_dvd _ ((A.ker n t).mp h)
  · rintro ⟨y,rfl⟩
    rw [map_mul,map_pow,down_apply,(A.pow_zero_iff n n).mpr le_rfl,zero_mul]

variable (prime : Function.Surjective (Int.cast : ℤ → k))

include prime in
theorem digits : KummerPreimage.Digits A.π := by
  intro x
  obtain ⟨i,hi⟩ := prime (A.ρ x)
  obtain ⟨s,hs⟩ := (A.kernel (x - i)).mp (by rw [map_sub,map_intCast,hi,sub_self])
  exact ⟨i,s,by rw [← hs,add_sub_cancel]⟩

include prime in
theorem rho_star (x : J) : A.ρ (star x) = A.ρ x := by
  obtain ⟨i,s,rfl⟩ := A.digits prime x
  have z : A.ρ (star A.π) = 0 := (A.kernel _).mpr A.associated.dvd_dvd.2
  rw [star_add,star_intCast,star_mul,map_add,map_mul,z,mul_zero,map_add,map_mul,
    A.pi_zero,zero_mul]

include prime in
theorem residue_star (hm : 0 < m) (x : A.R m) :
    A.residue hm (star x) = A.residue hm x := by
  obtain ⟨t,rfl⟩ := A.onto m x
  exact A.rho_star prime t

end Selmer.Cyclo.Data

#print axioms Selmer.Cyclo.Data.prepend_bijective
#print axioms Selmer.Cyclo.Data.card
#print axioms Selmer.Cyclo.Data.down_star
#print axioms Selmer.Cyclo.Data.down_ker
#print axioms Selmer.Cyclo.Data.digits
#print axioms Selmer.Cyclo.Data.residue_star
