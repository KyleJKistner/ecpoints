import MRField.Release.QACornerBox
import MRField.Coefficient

/-! Residue scalars of the actual cyclotomic order. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace QACorner
open MRField MRChecks MRChecks.Action Finset Polynomial
variable {p t : ℕ} [Fact p.Prime]

def residue (p t : ℕ) [Fact p.Prime] : Coeff.O p t →+* ZMod p :=
  (Coeff.realizes (p := p) (a := t) (1 : ZMod p) (by simp)).toRingHom

@[simp] theorem residue_z (p t : ℕ) [Fact p.Prime] :
    residue p t (Coeff.z p t) = 1 :=
  Coeff.realizes_z (1 : ZMod p) _

@[simp] theorem residue_pi (p t : ℕ) [Fact p.Prime] :
    residue p t (Coeff.pi p t) = 0 := by rw [Coeff.pi,map_sub,residue_z,map_one,sub_self]

theorem residue_sum (n : ℕ) :
    residue p t (∑ i ∈ range n, Coeff.z p t ^ i) = n := by simp

/-- The scalar on a first digit is forced by additivity and annihilation
of the uniformizer. This also works after changing the integral lattice. -/
theorem residue_smul {U V : Type} [AddCommGroup U] [Module (Coeff.O p t) U]
    [AddCommGroup V] [Module (ZMod p) V] (f : U →+ V)
    (kills : ∀ u, f (Coeff.pi p t • u) = 0) (a : Coeff.O p t) (x : U) :
    f (a • x) = residue p t a • f x := by
  have hz (y : U) : f (Coeff.z p t • y) = f y := by
    have e := kills y
    rw [Coeff.pi,sub_smul,one_smul,map_sub] at e
    exact sub_eq_zero.mp e
  have hpow (i : ℕ) : f (Coeff.z p t ^ i • x) = f x := by
    induction i with
    | zero => rw [pow_zero,one_smul]
    | succ i ih => rw [pow_succ' (Coeff.z p t) i,mul_smul,hz,ih]
  let := Coeff.rat_cyc (p^(t+1))
  obtain ⟨q,rfl⟩ := (Coeff.primitive p t).integralPowerBasisOfPrimePow.exists_eq_aeval' a
  rw [Coeff.basis_gen]
  induction q using Polynomial.induction_on' with
  | add v w hv hw => rw [map_add,add_smul,map_add,hv,hw,map_add,add_smul]
  | monomial i c =>
    rw [aeval_monomial,mul_smul,map_mul,map_pow,residue_z,one_pow,mul_one]
    change f ((c : Coeff.O p t) • Coeff.z p t ^ i • x) = residue p t (c : Coeff.O p t) • f x
    rw [map_intCast,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul,map_zsmul,hpow]

theorem residue_factor {ι : Type} [DecidableEq ι] (a : ι → Coeff.O p t)
    (S : Finset ι) (l : List ι) :
    residue p t (factor (Coeff.pi p t) a S l) = 1 := by
  induction l with
  | nil => simp [Action.factor]
  | cons i l ih => rw [Action.factor,map_mul,ih]; split <;> simp

theorem opposite {a b : Coeff.O p t}
    (e : (1 + Coeff.pi p t * a) * (1 + Coeff.pi p t * b) = 1) :
    residue p t b = -residue p t a := by
  have ne : Coeff.pi p t ≠ 0 :=
    sub_ne_zero.mpr ((Coeff.primitive p t).toInteger_isPrimitiveRoot.ne_one
      (one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.succ_ne_zero _)))
  have eq : a+b+Coeff.pi p t*a*b = 0 := by
    apply mul_left_cancel₀ ne
    calc
      _ = (1 + Coeff.pi p t * a)*(1 + Coeff.pi p t * b) - 1 := by ring
      _ = _ := by rw [e,sub_self,mul_zero]
  have h := congrArg (residue p t) eq
  simp only [map_add,map_mul,residue_pi,zero_mul,add_zero,map_zero] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm,h])

end QACorner
#print axioms QACorner.residue_smul
#print axioms QACorner.residue_factor
#print axioms QACorner.opposite
