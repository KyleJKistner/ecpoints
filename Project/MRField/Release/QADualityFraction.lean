import MRField.Release.QADualityPadic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Rational operators on a divisible primary group

We localize the ring of additive operators. No rational scalar is applied
directly to a torsion point. Divisibility proves injectivity of the map to
the rational ring, so identities between cleared operators descend.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace QADuality
open scoped TensorProduct nonZeroDivisors Classical

scoped instance primaryAlgebra (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] :
    Algebra ℤ_[p] (AddMonoid.End (AddCommGroup.primaryComponent M p)) :=
  (Scalars.action p M).toAlgebra' (fun z u => (Scalars.central z u).eq)

namespace Fraction
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [Ring R] [Algebra ℤ_[p] R]

abbrev RatRing (p : ℕ) [Fact p.Prime] (R : Type) [Ring R] [Algebra ℤ_[p] R] :=
  ℚ_[p] ⊗[ℤ_[p]] R

def lift (p : ℕ) [Fact p.Prime] (R : Type) [Ring R] [Algebra ℤ_[p] R] :
    R →ₐ[ℤ_[p]] RatRing p R := Algebra.TensorProduct.includeRight

local notation "S" => RatRing p R
local notation "ι" => lift p R

theorem unit_part {x : ℤ_[p]} (hx : x ≠ 0) :
    ((PadicInt.unitCoeff hx)⁻¹).val * x = (p : ℤ_[p]) ^ x.valuation := by
  conv_lhs => rhs; rw [PadicInt.unitCoeff_spec hx]
  rw [← mul_assoc,Units.inv_mul,one_mul]

/-- Replace a nonzero denominator by a power of p with no loss beyond
the valuation of that denominator. -/
theorem remove_unit {d : ℤ_[p]} (hd : d ≠ 0) {x : S} {a : R}
    (h : ι a = algebraMap ℤ_[p] S d * x) :
    ι (algebraMap ℤ_[p] R ((PadicInt.unitCoeff hd)⁻¹).val * a) = (p : S)^d.valuation * x := by
  rw [map_mul,AlgHom.commutes,h,← mul_assoc,← map_mul,unit_part hd,map_pow,map_natCast]

theorem denominator (x : ℚ_[p]) :
    ∃ (n : ℕ) (z : ℤ_[p]), (algebraMap ℤ_[p] ℚ_[p]) z = (p : ℚ_[p]) ^ n * x := by
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[p]) x
  have hb : b.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.property
  change x * algebraMap ℤ_[p] ℚ_[p] b.val = algebraMap ℤ_[p] ℚ_[p] a at h
  refine ⟨b.val.valuation,((PadicInt.unitCoeff hb)⁻¹).val * a,?_⟩
  rw [map_mul,← h,mul_comm x,← mul_assoc,← map_mul,unit_part hb,map_pow,map_natCast]

theorem injective (reg : ∀ n : ℕ, Function.Injective fun a : R => a * (p : R)^n) :
    Function.Injective ι := by
  intro a b h
  obtain ⟨c,hc⟩ := IsLocalizedModule.exists_of_eq («S» := nonZeroDivisors ℤ_[p])
    (f := TensorProduct.mk ℤ_[p] ℚ_[p] R 1) (x₁ := a) (x₂ := b) h
  have hn : c.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.property
  change c.val • a = c.val • b at hc
  rw [Algebra.smul_def,Algebra.smul_def] at hc
  have e := congrArg (algebraMap ℤ_[p] R ((PadicInt.unitCoeff hn)⁻¹).val * ·) hc
  rw [← mul_assoc,← mul_assoc,← map_mul,unit_part hn,map_pow,map_natCast] at e
  apply reg c.val.valuation
  dsimp only
  rw [((Nat.cast_commute p a).pow_left _).symm.eq,((Nat.cast_commute p b).pow_left _).symm.eq]
  exact e

variable {M : Type} [AddCommGroup M]
local notation "X" => AddCommGroup.primaryComponent M p

omit hp in
/-- Ambient divisibility implies divisibility inside the primary component. -/
theorem primary_surj (n : ℕ) (sur : Function.Surjective fun x : M => p^n • x) :
    Function.Surjective fun x : X => p^n • x := by
  intro x
  obtain ⟨t,ht⟩ := AddCommGroup.mem_primaryComponent.mp x.property
  obtain ⟨y,hy⟩ := sur x.val
  change p^n • y = x.val at hy
  exact ⟨⟨y,AddCommGroup.mem_primaryComponent.mpr ⟨t+n,by
    rw [pow_add,mul_smul,hy,ht]⟩⟩,Subtype.ext hy⟩

theorem faithful (sur : ∀ n : ℕ, Function.Surjective fun x : M => p^n • x) :
    Function.Injective (lift p (AddMonoid.End X)) := by
  apply injective
  intro n f g he
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := primary_surj n (sur n) x
  rw [← Nat.cast_pow] at he
  exact DFunLike.congr_fun he y

end Fraction
end QADuality
#print axioms QADuality.Fraction.remove_unit
#print axioms QADuality.Fraction.denominator
#print axioms QADuality.Fraction.faithful
