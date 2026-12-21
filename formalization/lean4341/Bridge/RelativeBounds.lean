import Bridge.RelativeScalars
import Bridge.RelativeStability

/-!
# Exponent bounds on the primitive cyclotomic factor

A uniform bound on the powers of the cyclotomic uniformizer annihilating
the relative Selmer group gives a uniform bound on its additive exponent
and implies point rank stability over the preceding cyclic field.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 7200
namespace ECPoints.RelativeTwist
open Selmer KummerPreimage Primitive FibreSubgroup
open Function Filter Topology
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.PrimePowerSwitch
open scoped Fin.CommRing Classical

variable (E : WeierstrassCurve ℚ) (p : Nat.Primes) (a : ℕ)
local notation "N" => p.val^(a+1)
local notation "B" => kernel (pow_succ p.val a)
variable (χ : Additive GQ →+ Fin (p.val ^ (a+1)))
local notation "V" => sel (B) E p χ
local notation "T" => rotation (B) E p χ 1
variable (K : Coef.Model p.val (p.val ^ (a+1)))
local notation "C" => K.C
local notation "hp" => Iff.mpr (Nat.irreducible_iff_nat_prime p.val) p.property
local notation "hN" => (rfl : (N) = p.val ^ (a+1))

def Bounded (r : ℕ) : Prop :=
  letI := selModule E p a χ K
  ∀ x : V, (C).π ^ r • x = 0

section Algebra

variable {A : Type} [AddCommGroup A] [Module K.A A]

theorem p_power_iff (n : ℕ) (x : A) :
    (C).π ^ (Nat.totient (N) * n) • x = 0 ↔ p.val ^ n • x = 0 := by
  obtain ⟨w,hw⟩ := ramification_power (C) (hp) (hN) K.primitive n
  rw [← Nat.cast_smul_eq_nsmul K.A,Nat.cast_pow,← hw,mul_comm _ (w : K.A),mul_smul]
  exact w.isUnit.smul_eq_zero.symm

theorem p_power_of_pi {r : ℕ} (x : A) (hx : (C).π ^ r • x = 0) :
    p.val ^ r • x = 0 := by
  have hd : (C).π ∣ (p.val : K.A) := ((C).kernel _).mp
    (by rw [map_natCast,ZMod.natCast_self])
  obtain ⟨w,hw⟩ := pow_dvd_pow_of_dvd hd r
  rw [← Nat.cast_smul_eq_nsmul K.A,Nat.cast_pow,hw,mul_comm _ w,mul_smul,hx,smul_zero]

end Algebra

theorem bounded_iff (n : ℕ) : Bounded E p a χ K (Nat.totient (N) * n) ↔
    ∀ x : V, p.val ^ n • x = 0 :=
  letI := selModule E p a χ K
  forall_congr' (p_power_iff p a K n)

theorem additive_bound {r : ℕ} (h : Bounded E p a χ K r) :
    ∀ x : V, p.val ^ r • x = 0 :=
  letI := selModule E p a χ K
  fun x => p_power_of_pi p a K x (h x)

theorem additive_exponent {r : ℕ} (h : Bounded E p a χ K r) :
    ∃ k : ℕ, 0 < k ∧ ∀ x : V, k • x = 0 :=
  ⟨_,pow_pos p.property.pos r,additive_bound E p a χ K h⟩


theorem rank_of_exponent [E.IsElliptic]
    (F₀ F : IntermediateField ℚ QB) [NumberField F]
    (top : ∀ g : GQ, g ∈ F.fixingSubgroup ↔ χ (.ofMul g) = 0)
    (old : ∀ g : GQ, g ∈ F₀.fixingSubgroup ↔ χ (.ofMul g) ∈ B)
    (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) (sur : Surjective χ)
    {r : ℕ} (h : Bounded E p a χ K r) :
    Module.rank ℤ ((Curve.variety E).Point F) = Module.rank ℤ ((Curve.variety E).Point F₀) :=
  rank_of_bound (B) E p χ F₀ F top old lc sur (pow_pos p.property.pos r)
    (additive_bound E p a χ K h)

end ECPoints.RelativeTwist

#print axioms ECPoints.RelativeTwist.bounded_iff
#print axioms ECPoints.RelativeTwist.additive_exponent
#print axioms ECPoints.RelativeTwist.rank_of_exponent
