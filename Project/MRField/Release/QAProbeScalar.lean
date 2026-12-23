import MRField.Release.QAProbeReduction
import MRField.Coefficient

/-! A residual identification may be specified additively. Its scalar
compatibility is forced by the kernel and the integral power basis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace QAProbe
open MRField MRChecks.Power Polynomial
variable {p t : ℕ} [Fact p.Prime]

def residue (p t : ℕ) [Fact p.Prime] : Coeff.O p t →+* ZMod p :=
  (Coeff.realizes (p := p) (a := t) (1 : ZMod p) (by simp)).toRingHom

theorem residue_z (p t : ℕ) [Fact p.Prime] : residue p t (Coeff.z p t) = 1 :=
  Coeff.realizes_z _ _

theorem residue_pi (p t : ℕ) [Fact p.Prime] : residue p t (Coeff.pi p t) = 0 := by
  rw [Coeff.pi,map_sub,residue_z,map_one,sub_self]

variable {U V : Type} [AddCommGroup U] [Module (Coeff.O p t) U]
    [AddCommGroup V] [Module (ZMod p) V]

structure Residual (p t : ℕ) [Fact p.Prime] (U V : Type) [AddCommGroup U]
    [Module (Coeff.O p t) U] [AddCommGroup V] where
  red : U →+ V
  sur : Function.Surjective red
  kernel : ∀ x, red x = 0 ↔ x ∈ multiples (Coeff.pi p t) 1 U

namespace Residual
variable (C : Residual p t U V)

omit [Module (ZMod p) V] in
theorem kill (u : U) : C.red (Coeff.pi p t • u) = 0 :=
  (C.kernel _).mpr ⟨u,by rw [pow_one]⟩

omit [Module (ZMod p) V] in
theorem z_pow (i : ℕ) (u : U) : C.red (Coeff.z p t ^ i • u) = C.red u := by
  induction i with
  | zero => rw [pow_zero,one_smul]
  | succ i ih =>
    rw [pow_succ' (Coeff.z p t) i,mul_smul,← ih]
    apply sub_eq_zero.mp
    rw [← map_sub]
    simpa only [one_smul,sub_smul,Coeff.pi] using C.kill (Coeff.z p t ^ i • u)

theorem equiv (a : Coeff.O p t) (u : U) : C.red (a • u) = residue p t a • C.red u := by
  let _ := Coeff.rat_cyc (p^(t+1))
  obtain ⟨q,rfl⟩ := (Coeff.primitive p t).integralPowerBasisOfPrimePow.exists_eq_aeval' a
  rw [Coeff.basis_gen]
  induction q using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,add_smul,map_add,hf,hg,map_add,add_smul]
  | monomial i c =>
    rw [aeval_monomial,show (algebraMap ℤ (Coeff.O p t)) c = (c : Coeff.O p t) from rfl,map_mul,map_pow,residue_z,map_intCast,
      one_pow,mul_one,mul_smul,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul,
      map_zsmul,C.z_pow]

abbrev modPi :
    letI := Module.compHom V (residue p t)
    ModPi (Coeff.pi p t) U V :=
  letI := Module.compHom V (residue p t)
  { red := { C.red with map_smul' := C.equiv }
    sur := C.sur
    kernel := C.kernel }

end Residual
end QAProbe

#print axioms QAProbe.residue_pi
#print axioms QAProbe.Residual.equiv
#print axioms QAProbe.Residual.modPi
