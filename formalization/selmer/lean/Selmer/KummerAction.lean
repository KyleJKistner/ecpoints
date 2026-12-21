import Selmer.LocalQuotient
import Selmer.Residue

/-!
# The old Kummer corrections from a field action

The input includes one nontrivial p-th root of unity in a field, a ring
action and p-th roots of rational integers. This file constructs the
cyclotomic character and the Kummer cocycles. The subsequent modules
derive disjointness and normalization on inertia from finite faithful
inertia actions, residues and values. They then pass to enlarged local
records. No Kummer exponent table or tame generator is supplied.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.KummerAction
open Boundary Frobenius OldPrimes

variable {k F R Γ S : Type*} [Field k] [Field F] [CommRing R] [Group Γ]

/-- The cast hypotheses are the usual description of a prime field k
of characteristic p. The field F need only have characteristic different
from p for the computation of the roots of unity. -/
structure Roots (k F : Type*) [Field k] [Field F] where
  p : ℕ
  char : ∀ n : ℕ, (n : k) = 0 ↔ p ∣ n
  rep : ∀ a : k, ∃ n : ℕ, (n : k) = a
  prime_to : (p : F) ≠ 0
  u : F
  power : u ^ p = 1
  nontrivial : u ≠ 1

theorem geom {x : F} {n : ℕ} (hx : x^n = 1) (hn : x ≠ 1) :
    ∑ j ∈ Finset.range n, x^j = 0 := by
  have e (m : ℕ) : (x-1) * (∑ j ∈ Finset.range m, x^j) = x^m - 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  exact (mul_eq_zero.mp ((e n).trans (sub_eq_zero.mpr hx))).resolve_left
    (sub_ne_zero.mpr hn)

namespace Roots
variable (D : Roots k F)

theorem pos : 0 < D.p := Nat.pos_of_ne_zero fun h => D.prime_to (by rw [h,Nat.cast_zero])

theorem gt_one : 1 < D.p := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
  ⟨D.pos.ne',fun h => D.nontrivial (by simpa only [h,pow_one] using D.power)⟩

private theorem congr_le {a b : ℕ} (h : (a : k) = (b : k)) (le : a ≤ b) :
    D.u^a = D.u^b := by
  have hd : D.p ∣ (b-a) := (D.char _).mp (by rw [Nat.cast_sub le,h,sub_self])
  obtain ⟨m,hm⟩ := hd
  have e : D.p*m + a = b := by rw [← hm, Nat.sub_add_cancel le]
  rw [← e, pow_add, pow_mul, D.power, one_pow, one_mul]

theorem congr {a b : ℕ} (h : (a : k) = (b : k)) : D.u^a = D.u^b := by
  rcases Nat.le_total a b with le|le
  · exact D.congr_le h le
  · exact (D.congr_le h.symm le).symm

def ζ (x : k) : F := D.u ^ (D.rep x).choose

theorem nat (n : ℕ) : D.ζ (n : k) = D.u^n := D.congr (D.rep n).choose_spec

@[simp] theorem zero : D.ζ 0 = 1 := by simpa using D.nat 0
@[simp] theorem one : D.ζ 1 = D.u := by simpa using D.nat 1

theorem add (x y : k) : D.ζ (x+y) = D.ζ x * D.ζ y := by
  obtain ⟨a,rfl⟩ := D.rep x
  obtain ⟨b,rfl⟩ := D.rep y
  rw [← Nat.cast_add, D.nat, D.nat, D.nat, pow_add]

theorem mul_nat (x : k) (n : ℕ) : D.ζ (x*n) = D.ζ x ^ n := by
  obtain ⟨a,rfl⟩ := D.rep x
  rw [← Nat.cast_mul, D.nat, D.nat, pow_mul]

theorem torsion (x : k) : D.ζ x ^ D.p = 1 := by
  rw [← D.mul_nat, (D.char _).mpr (dvd_refl _), mul_zero, D.zero]

theorem nonzero (x : k) : D.ζ x ≠ 0 := by
  intro h
  have he := D.torsion x
  rw [h, zero_pow D.pos.ne'] at he
  exact zero_ne_one he

theorem eq_zero {a : k} (h : D.ζ a = 1) : a = 0 := by
  by_contra ha
  obtain ⟨n,hn⟩ := D.rep a⁻¹
  have e := D.mul_nat a n
  rw [hn, mul_inv_cancel₀ ha, D.one, h, one_pow] at e
  exact D.nontrivial e

theorem injective : Function.Injective D.ζ := by
  intro x y h
  apply sub_eq_zero.mp
  apply D.eq_zero
  apply mul_right_cancel₀ (D.nonzero y)
  rw [← D.add,sub_add_cancel,one_mul,h]

/-- Orthogonality proves exhaustion from one root, without assuming the
classification of the roots in F. -/
theorem exhaust (x : F) (hx : x ^ D.p = 1) : ∃ a, D.ζ a = x := by
  by_contra hn
  have e : ∑ i ∈ Finset.range D.p, (∑ j ∈ Finset.range D.p, (D.u^i*x)^j) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply geom
    · rw [mul_pow, ← D.nat, D.torsion, hx, one_mul]
    · intro h
      apply hn
      refine ⟨-(i : k),mul_left_cancel₀ (D.nonzero i) ?_⟩
      rw [← D.add, add_neg_cancel, D.zero, D.nat, h]
  have vanish (j : ℕ) (hj : j ∈ Finset.range D.p) (hnj : j ≠ 0) :
      (∑ i ∈ Finset.range D.p, (D.u^i*x)^j) = 0 := by
    have h : D.u^j ≠ 1 := by
      intro eq
      rw [← D.nat] at eq
      have hd := (D.char _).mp (D.eq_zero eq)
      exact hnj (by simpa only [Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] using
        Nat.dvd_iff_mod_eq_zero.mp hd)
    have hv := geom (D.torsion j) (by rw [D.nat]; exact h)
    rw [D.nat] at hv
    have sq (i : ℕ) : (D.u^i*x)^j = (D.u^j)^i * x^j := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
    simp only [sq, ← Finset.sum_mul, hv, zero_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr D.pos) vanish] at e
  exact D.prime_to (by simpa using e)

def read (x : F) (hx : x ^ D.p = 1) : k := (D.exhaust x hx).choose

theorem read_spec (x : F) (hx : x ^ D.p = 1) : D.ζ (D.read x hx) = x :=
  (D.exhaust x hx).choose_spec

end Roots

namespace Roots
variable (D : Roots k F) (L : Γ →* (F →+* F))

theorem comp_apply (g h : Γ) (x : F) : L (g*h) x = L g (L h x) := by
  rw [map_mul]
  rfl

/-- The multiplier on roots of unity is determined by the group action. -/
def scalar (g : Γ) : k :=
  D.read (L g D.u) (by rw [← map_pow,D.power,map_one])

theorem scalar_spec (g : Γ) : D.ζ (D.scalar L g) = L g D.u :=
  D.read_spec _ _

theorem equiv (g : Γ) (x : k) : D.ζ (D.scalar L g * x) = L g (D.ζ x) := by
  obtain ⟨n,rfl⟩ := D.rep x
  rw [D.mul_nat, D.nat, map_pow, D.scalar_spec]

def χ : Γ →* k where
  toFun := D.scalar L
  map_one' := by
    apply D.injective
    rw [D.scalar_spec, map_one, D.one]
    rfl
  map_mul' g h := by
    apply D.injective
    rw [D.equiv, D.scalar_spec, D.scalar_spec, comp_apply]

theorem action (g : Γ) (x : k) : D.ζ (D.χ L g * x) = L g (D.ζ x) :=
  D.equiv L g x

def cyclo (ι : k →+* R) : Γ →* R := ι.toMonoidHom.comp (D.χ L)

include D in
theorem star_base [StarRing R] (ι : k →+* R) (x : k) : star (ι x) = ι x := by
  obtain ⟨n,rfl⟩ := D.rep x
  rw [map_natCast, star_natCast]

theorem star_cyclo [StarRing R] (ι : k →+* R) (g : Γ) :
    star (D.cyclo L ι g) = D.cyclo L ι g := D.star_base ι (D.χ L g)

end Roots

/-- A p-th root of a nonzero rational integer. -/
structure Radical (D : Roots k F) (q : ℕ) where
  α : F
  power : α^D.p = q
  hn : (q : F) ≠ 0

namespace Radical
variable {D : Roots k F} {q : ℕ} (X : Radical D q) (L : Γ →* (F →+* F))

theorem nonzero : X.α ≠ 0 :=
  (pow_ne_zero_iff D.pos.ne').mp (by rw [X.power]; exact X.hn)

theorem torsion (g : Γ) : (L g X.α / X.α)^D.p = 1 := by
  rw [div_pow,← map_pow,X.power,map_natCast,div_self X.hn]

def exponent (g : Γ) : k := D.read (L g X.α / X.α) (X.torsion L g)

theorem action (g : Γ) : D.ζ (X.exponent L g) = L g X.α / X.α := D.read_spec _ _

theorem action_mul (g : Γ) : D.ζ (X.exponent L g) * X.α = L g X.α := by
  rw [X.action,div_mul_cancel₀ _ X.nonzero]

theorem zero_iff (g : Γ) : X.exponent L g = 0 ↔ L g X.α = X.α := by
  constructor
  · intro h
    rw [← X.action_mul L g,h,D.zero,one_mul]
  · intro h
    apply D.injective
    rw [X.action,h,div_self X.nonzero,D.zero]

theorem crossed (g h : Γ) :
    X.exponent L (g*h) = X.exponent L g + D.χ L g * X.exponent L h := by
  apply D.injective
  rw [D.add, D.action, X.action, X.action, X.action, map_div₀, mul_comm,
    div_mul_div_cancel₀ ((map_ne_zero (L g)).mpr X.nonzero), Roots.comp_apply]

def κ (ι : k →+* R) (g : Γ) : R := ι (X.exponent L g)

theorem cocycle (ι : k →+* R) (g h : Γ) :
    X.κ L ι (g*h) = X.κ L ι g + D.cyclo L ι g * X.κ L ι h := by
  simp only [κ, X.crossed, map_add, map_mul]
  rfl

theorem fixed [StarRing R] (ι : k →+* R) (g : Γ) :
    star (X.κ L ι g) = X.κ L ι g := D.star_base _ _

end Radical


end Selmer.KummerAction

#print axioms Selmer.KummerAction.Roots.injective
#print axioms Selmer.KummerAction.Roots.exhaust
#print axioms Selmer.KummerAction.Roots.action
#print axioms Selmer.KummerAction.Roots.star_cyclo
#print axioms Selmer.KummerAction.Radical.action_mul
#print axioms Selmer.KummerAction.Radical.crossed
#print axioms Selmer.KummerAction.Radical.cocycle
#print axioms Selmer.KummerAction.Radical.fixed

