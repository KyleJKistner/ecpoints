import Selmer.KummerControlDiagonal

/-!
# Splitting one cyclic summand by a least-valuation relation

The coefficient input is the usual expansion of a nonzero scalar as
a power of the uniformizer times a unit, and regularity of the uniformizer.
The proof uses arbitrary generators, including redundant ones.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage

variable {R Y : Type*} [CommRing R] [AddCommGroup Y] [Module R Y] {π : R}

/-- Valuation and cancellation properties of a uniformizer. -/
structure Uniformizer (π : R) : Prop where
  regular : Function.Injective (fun x : R => π • x)
  factor : ∀ x : R, x ≠ 0 → ∃ (n : ℕ) (u : Rˣ), x = π ^ n * ↑u

namespace Uniformizer
variable {I : Type*} (f : (I → R) →ₗ[R] Y)

theorem pivot (U : Uniformizer π) (h : ¬Function.Injective f) :
    ∃ (i : I) (m : ℕ) (v : I → R), v i = 1 ∧ π ^ m • f v = 0 ∧
      ∀ x, f x = 0 → π ^ m ∣ x i := by
  classical
  let prop := fun m : ℕ => ∃ (x : I → R) (i : I) (u : Rˣ), f x = 0 ∧ x i = π ^ m * ↑u
  have ex : ∃ m, prop m := by
    by_contra bad
    apply h
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    funext i
    by_contra ne
    obtain ⟨m,u,hu⟩ := U.factor (x i) ne
    exact bad ⟨m,x,i,u,hx,hu⟩
  let m := Nat.find ex
  obtain ⟨x,i,u,hx,hi⟩ := Nat.find_spec ex
  have divides (y : I → R) (hy : f y = 0) (j : I) : π ^ m ∣ y j := by
    by_cases hz : y j = 0
    · rw [hz]
      exact dvd_zero _
    obtain ⟨n,t,ht⟩ := U.factor _ hz
    have mn : m ≤ n := Nat.find_min' ex ⟨y,j,t,hy,ht⟩
    rw [ht]
    exact dvd_mul_of_dvd_left (pow_dvd_pow π mn) _
  choose w hw using divides x hx
  have wi : w i = ↑u := KummerControl.power_injective U.regular m ((hw i).symm.trans hi)
  have kill : π ^ m • f w = 0 := by
    rw [← map_smul,show π ^ m • w = x from (funext hw).symm,hx]
  refine ⟨i,m,(↑u⁻¹ : R) • w,?_,?_,fun y hy => divides y hy i⟩
  · rw [Pi.smul_apply,wi,smul_eq_mul,Units.inv_mul]
  · rw [map_smul,smul_comm,kill,smul_zero]

section Complement
variable [DecidableEq I] (i : I)

/-- Extend coordinates on the complement of i by zero at i. -/
def insertZero : ({j : I // j ≠ i} → R) →ₗ[R] (I → R) where
  toFun x j := if h : j ≠ i then x ⟨j,h⟩ else 0
  map_add' _ _ := by funext j; by_cases h : j = i <;> simp [h]
  map_smul' _ _ := by funext j; by_cases h : j = i <;> simp [h]

theorem at_zero (x : {j : I // j ≠ i} → R) : insertZero i x i = 0 := by simp [insertZero]

theorem in_complement (x : I → R) (h : x i = 0) :
    f x ∈ LinearMap.range (f ∘ₗ insertZero i) := by
  refine ⟨fun j => x j.val,congrArg f (funext fun j => ?_)⟩
  by_cases hj : j ≠ i
  · simp [insertZero,hj]
  · simp [insertZero,not_not.mp hj,h]

abbrev cyclic (π : R) (m : ℕ) := R ⧸ Ideal.span ({π ^ m} : Set R)

/-- A least-valuation relation isolates an entire cyclic summand. -/
def split (m : ℕ) (v : I → R) (onto : Function.Surjective f) (hi : v i = 1)
    (kill : π ^ m • f v = 0) (divides : ∀ x, f x = 0 → π ^ m ∣ x i) :
    Y ≃ₗ[R] cyclic π m × LinearMap.range (f ∘ₗ insertZero i) := by
  let g := f ∘ₗ insertZero i
  let p : cyclic π m →ₗ[R] Y :=
    Submodule.liftQSpanSingleton (π ^ m) (LinearMap.toSpanSingleton R Y (f v)) kill
  let q := p.coprod (LinearMap.range g).subtype
  suffices Function.Bijective q from (LinearEquiv.ofBijective q this).symm
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨r,w⟩ h
    change p r + w.val = 0 at h
    have hr : r = 0 := by
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective r
      obtain ⟨z,hz⟩ := w.property
      have hx : f (a • v + insertZero i z) = 0 := by
        rw [map_add,map_smul,show f (insertZero i z) = w.val from hz]
        exact h
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.mem_span_singleton.mpr
      simpa only [Pi.add_apply,Pi.smul_apply,hi,smul_eq_mul,mul_one,at_zero,add_zero]
        using divides _ hx
    rw [hr,map_zero,zero_add] at h
    exact Prod.ext hr (Subtype.ext h)
  · intro y
    obtain ⟨x,rfl⟩ := onto y
    have mem := in_complement f i (x - x i • v) (by
      rw [Pi.sub_apply,Pi.smul_apply,hi,smul_eq_mul,mul_one,sub_self])
    refine ⟨(Ideal.Quotient.mk _ (x i),⟨_,mem⟩),?_⟩
    change x i • f v + f (x - x i • v) = f x
    rw [map_sub,map_smul,add_sub_cancel]

end Complement
end Uniformizer
end Selmer.KummerPreimage

#print axioms Selmer.KummerPreimage.Uniformizer.pivot
#print axioms Selmer.KummerPreimage.Uniformizer.split
