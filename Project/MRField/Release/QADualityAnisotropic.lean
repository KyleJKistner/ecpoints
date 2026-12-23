import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.Noetherian.Basic

/-!
# An integral annihilator argument for adjoint support

An adjoint pair f,g in a finite ℤ-algebra has the required property if
ker(f g f) = ker(f) for left multiplication. Dropping the initial zero
coefficients from an integral relation for g f gives an explicit
factorization of a nonzero integer multiple of f through g. There is
no trace or height on the module of points in this argument.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace QADuality.Aniso
open Polynomial

variable {R : Type*} [Ring R] {f g : R}

def Detects (f g : R) : Prop := ∀ y : R, f * (g * f * y) = 0 → f * y = 0

theorem of_both (a : ∀ y : R, g * (f * y) = 0 → f * y = 0)
    (b : ∀ y : R, f * (g * y) = 0 → g * y = 0) : Detects f g := by
  intro y h
  rw [mul_assoc g] at h
  exact a _ (b _ h)

theorem strip (h : Detects f g) (p : ℤ[X]) (hp : p ≠ 0)
    (e : f * aeval (g*f) p = 0) :
    ∃ q : ℤ[X], q.coeff 0 ≠ 0 ∧ f * aeval (g*f) q = 0 := by
  by_cases hz : p.coeff 0 = 0
  · have hdiv : X * p.divX = p := by simpa only [hz,map_zero,add_zero] using p.X_mul_divX_add
    have hd : p.divX ≠ 0 := by
      intro h0
      exact hp (by rw [← hdiv,h0,mul_zero])
    have small : p.divX.natDegree < p.natDegree := by
      rw [natDegree_divX_eq_natDegree_tsub_one]
      have hn : p.natDegree ≠ 0 := fun hn => hd (divX_eq_zero_iff.mpr (eq_C_of_natDegree_eq_zero hn))
      omega
    apply strip h p.divX hd
    apply h
    have eq : aeval (g*f) p = g*f*aeval (g*f) p.divX := by
      conv_lhs => rw [← hdiv,map_mul,aeval_X]
    rw [← eq,e]
  · exact ⟨p,hz,e⟩
termination_by p.natDegree

theorem factor [Module.Finite ℤ R] (h : Detects f g) :
    ∃ (m : ℤ) (q : ℤ[X]), m ≠ 0 ∧ m • f = f * (g * f) * aeval (g*f) q := by
  obtain ⟨p,hp,ep⟩ := Algebra.IsIntegral.isIntegral (R := ℤ) (g*f)
  change aeval (g*f) p = 0 at ep
  obtain ⟨q,hq,e⟩ := strip h p hp.ne_zero (by rw [ep,mul_zero])
  refine ⟨-q.coeff 0,q.divX,neg_ne_zero.mpr hq,?_⟩
  have eq : aeval (g*f) q = g*f*aeval (g*f) q.divX + (q.coeff 0 : R) := by
    conv_lhs => rw [← q.X_mul_divX_add,map_add,map_mul,aeval_X,aeval_C,algebraMap_int_eq]
    rfl
  rw [eq,mul_add,← mul_assoc] at e
  rw [neg_smul,zsmul_eq_mul,(Int.cast_commute _ f).eq]
  exact (eq_neg_of_add_eq_zero_left e).symm

theorem kills [Module.Finite ℤ R] {B : Type*} [Ring B] (ρ : R →+* B)
    (h : Detects f g) (hg : ρ g = 0) :
    ∃ m : ℤ, m ≠ 0 ∧ m • ρ f = 0 := by
  obtain ⟨m,q,hm,e⟩ := factor h
  refine ⟨m,hm,?_⟩
  rw [← map_zsmul,e,map_mul,map_mul,map_mul,hg,zero_mul,mul_zero,zero_mul]

end QADuality.Aniso
#print axioms QADuality.Aniso.strip
#print axioms QADuality.Aniso.factor
#print axioms QADuality.Aniso.kills
