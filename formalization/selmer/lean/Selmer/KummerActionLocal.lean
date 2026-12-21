import Selmer.KummerAction

/-!
# Reduction, inertia and Frobenius for actual field radicals

The integral elements form a subring B with residue homomorphism red.
A power-integrality hypothesis is enough. No injectivity on torsion,
pointwise fixed roots, or exponent readings are assumed.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.KummerAction
open Boundary OldPrimes

variable {k F K R Γ S : Type*} [Field k] [Field F] [Field K] [CommRing R] [Group Γ]
  {D : Roots k F}

/-- A residue chart. B may be the valuation ring at a prime in
the finite field extension whose multiplicative action is recorded. -/
structure Reduction (D : Roots k F) (K : Type*) [Field K] where
  B : Subring F
  red : B →+* K
  prime_to : (D.p : K) ≠ 0
  integral : ∀ (x : F) (n : ℕ), 0 < n → x^n ∈ B → x ∈ B

namespace Reduction
variable (J : Reduction D K)

def zeta (u : k) : J.B :=
  ⟨D.ζ u, J.integral _ _ D.pos (by rw [D.torsion]; exact J.B.one_mem)⟩

@[simp] theorem zeta_val (u : k) : ((J.zeta u : J.B) : F) = D.ζ u := rfl

theorem zeta_power (u : k) : J.zeta u ^ D.p = 1 := by
  apply Subtype.ext
  rw [Subring.coe_pow, zeta_val, D.torsion, Subring.coe_one]

theorem zeta_add (u v : k) : J.zeta (u+v) = J.zeta u * J.zeta v :=
  Subtype.ext (D.add u v)

def redζ (u : k) : K := J.red (J.zeta u)

theorem redζ_add (u v : k) : J.redζ (u+v) = J.redζ u * J.redζ v := by
  simp only [redζ, J.zeta_add, map_mul]

@[simp] theorem redζ_zero : J.redζ 0 = 1 := by
  have e : J.zeta 0 = 1 := Subtype.ext D.zero
  rw [redζ,e,map_one]

theorem redζ_torsion (u : k) : J.redζ u ^ D.p = 1 := by
  rw [redζ,← map_pow, zeta_power, map_one]

/-- A nontrivial p-th root cannot reduce to 1. Otherwise reducing its
vanishing geometric sum would give p = 0 in the residue field. -/
theorem torsion_trivial (x : J.B) (hx : x^D.p = 1) (h : J.red x = 1) : x = 1 := by
  apply Subtype.ext
  change (x : F) = 1
  by_contra hn
  have e : (x : F)^D.p = 1 := by rw [← Subring.coe_pow,hx,Subring.coe_one]
  have z : ∑ i ∈ Finset.range D.p, x^i = 0 := by
    apply Subtype.ext
    change J.B.subtype (∑ i ∈ Finset.range D.p, x^i) = J.B.subtype 0
    simp only [map_sum, map_zero, map_pow, Subring.subtype_apply]
    exact geom e hn
  have w := congrArg J.red z
  simp only [map_sum,map_pow,h,one_pow,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,mul_one,map_zero] at w
  exact J.prime_to w

theorem redζ_injective : Function.Injective J.redζ := by
  intro u v he
  have e : J.redζ (u - v) = 1 := by
    rw [sub_eq_add_neg,J.redζ_add,he, ← J.redζ_add, add_neg_cancel,J.redζ_zero]
  have h := J.torsion_trivial _ (J.zeta_power _) e
  exact sub_eq_zero.mp (D.eq_zero (congrArg Subtype.val h))

theorem redζ_nat (n : ℕ) : J.redζ (n : k) = J.redζ 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,J.redζ_add,ih,pow_succ]

def radical {a : ℕ} (X : Radical D a) : J.B :=
  ⟨X.α, J.integral _ _ D.pos (by
    rw [X.power, ← Subring.coe_natCast J.B]
    exact Subtype.property _)⟩

@[simp] theorem radical_val {a : ℕ} (X : Radical D a) :
    ((J.radical X : J.B) : F) = X.α := rfl

theorem radical_power {a : ℕ} (X : Radical D a) :
    J.radical X ^ D.p = (a : J.B) := by
  apply Subtype.ext
  rw [Subring.coe_pow, radical_val,X.power,Subring.coe_natCast]

theorem radical_unit {a : ℕ} (X : Radical D a) (ha : (a : K) ≠ 0) :
    J.red (J.radical X) ≠ 0 := by
  apply (pow_ne_zero_iff D.pos.ne').mp
  rw [← map_pow,J.radical_power,map_natCast]
  exact ha

variable (L : Γ →* (F →+* F))

/-- Specify the effect of an element on reductions of integral inputs
whenever the transformed input is also integral. -/
def Acts (g : Γ) (q : ℕ) : Prop :=
  ∀ x y : J.B, L g (x : F) = (y : F) → J.red y = J.red x ^ q

theorem acts_cyclo (g : Γ) (q : ℕ) (h : J.Acts L g q) :
    D.χ L g = (q : k) := by
  apply J.redζ_injective
  rw [J.redζ_nat]
  exact h (J.zeta 1) (J.zeta (D.χ L g)) (by
    simpa only [J.zeta_val, mul_one] using (D.action L g 1).symm)

theorem unit_inert {a : ℕ} (X : Radical D a) (ha : (a : K) ≠ 0) (g : Γ)
    (h : ∀ x y : J.B, L g (x : F) = (y : F) → J.red y = J.red x) :
    X.exponent L g = 0 := by
  apply J.redζ_injective
  rw [J.redζ_zero]
  have e := h (J.radical X) (J.zeta (X.exponent L g) * J.radical X) (X.action_mul L g).symm
  rw [map_mul] at e
  apply mul_right_cancel₀ (J.radical_unit X ha)
  rw [one_mul]
  exact e

theorem frob {a : ℕ} (X : Radical D a) (ha : (a : K) ≠ 0) (g : Γ)
    {q e : ℕ} (size : q = 1 + D.p * e) (h : J.Acts L g q) :
    J.redζ (X.exponent L g) = (a : K)^e := by
  have h₁ := h (J.radical X) (J.zeta (X.exponent L g) * J.radical X) (X.action_mul L g).symm
  rw [map_mul, size,pow_add,pow_one,pow_mul,← map_pow,J.radical_power,map_natCast,mul_comm _ ((a : K)^e)] at h₁
  exact mul_right_cancel₀ (J.radical_unit X ha) h₁

end Reduction
end Selmer.KummerAction

#print axioms Selmer.KummerAction.Reduction.torsion_trivial
#print axioms Selmer.KummerAction.Reduction.redζ_injective
#print axioms Selmer.KummerAction.Reduction.acts_cyclo
#print axioms Selmer.KummerAction.Reduction.unit_inert
#print axioms Selmer.KummerAction.Reduction.frob

