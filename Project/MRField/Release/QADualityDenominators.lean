import MRField.Release.QADualityFaithful

/-!
# Clearing arbitrary character-field vectors into the trace lattice

Integral scalars act through the chosen embedding of the cyclotomic
order. First clear a p-power using the comparison on scalar actions.
The ramification unit then gives a genuine parameter power.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6600
namespace QADuality.Comparison
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open Matrix Groups MumfordTate MRScout.Abelian MRScout.Fields MRScout.Digits
open MRField Orbit QAInterp
open scoped OAI.NumberTheory.Transcendence.MumfordTate Classical
attribute [local instance] MRScout.Analytic.exponential
variable {K : IntermediateField ℚ ℂ} [NumberField K] {A : SAV.AbVar K}
    {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}
variable (p a : ℕ) [hp : Fact p.Prime] (e : (n → ℤ) ≃ₗ[ℤ] MRScout.Digits.L A)
local notation "P" => A.Point (AlgebraicClosure K)
local notation "Y" => QAInterp.Trace A p a
local notation "V" => Points p a (Geom A)
local notation "H" => LastStep p a
local notation "F" => Cyclo.L p a
local notation "O" => Coeff.O p a
local notation "ϖ" => Coeff.pi p a
local notation "ζ" => Cyclo.zeta p a
local notation "ℓ" => prime p
local notation "f₀" => Adic.coord (prime p) e
local notation "ρ" => QAInterp.rep (pointAction A K) p a
local notation "B" => CategoryTheory.End (group A)
local notation "ι" => Cyclo.integral p a
local notation "c" => embed p a e
local notation "π₀" => ζ-1
local notation "u" => Cofinal.unit p a


attribute [local instance] Arithmetic.rationalCyclotomic

omit [DecidableEq n] [Fintype n] in
theorem order_smul (s : O) (x : Y) : c (s • x) = ι s • c x := by
  obtain ⟨q,rfl⟩ := (Coeff.primitive p a).integralPowerBasisOfPrimePow.exists_eq_aeval' s
  rw [Coeff.basis_gen]
  induction q using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,add_smul,map_add,hf,hg,map_add,add_smul]
  | monomial i z =>
    rw [Polynomial.aeval_monomial,map_mul,map_pow,Cyclo.integral_z]
    change c (((z : O)*Coeff.z p a^i) • x) = (ι (z : O) * ζ^i) • c x
    rw [map_intCast,mul_smul,mul_smul,Int.cast_smul_eq_zsmul,
      Int.cast_smul_eq_zsmul,map_zsmul]
    suffices c (Coeff.z p a ^ i • x) = ζ ^ i • c x by rw [this]
    induction i with
    | zero => rw [pow_zero,pow_zero,one_smul,one_smul]
    | succ i ih => rw [pow_succ' (Coeff.z p a) i,pow_succ' ζ,mul_smul,mul_smul,translate,ih]

omit [DecidableEq n] [Fintype n] in
theorem nat_power (r : ℕ) (x : Y) : c ((p^r : ℕ) • x) = (p : F)^r • c x := by
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul F,Nat.cast_pow]

theorem clear_p (v : n → F) : ∃ (r : ℕ) (x : Y), c x = (p : F)^r • v := by
  have mem : v ∈ Submodule.span F (Set.range c) := by rw [span];trivial
  induction mem using Submodule.span_induction with
  | mem v h =>
    obtain ⟨x,rfl⟩ := h
    exact ⟨0,x,by rw [pow_zero,one_smul]⟩
  | zero => exact ⟨0,0,by rw [map_zero,smul_zero]⟩
  | add v w _ _ hv hw =>
    obtain ⟨r,x,hx⟩ := hv
    obtain ⟨s,y,hy⟩ := hw
    refine ⟨r+s,(p^s : ℕ) • x + (p^r : ℕ) • y,?_⟩
    rw [map_add,nat_power,nat_power,hx,hy,← mul_smul,← mul_smul,mul_comm ((p : F)^s),
      pow_add (p : F) r s,smul_add]
  | smul s v _ hv =>
    obtain ⟨r,x,hx⟩ := hv
    obtain ⟨m,_,_,hu,hM⟩ := scalar p a e s
    refine ⟨m+r,hu.tate x,?_⟩
    have he := hM x
    rw [← Nat.cast_pow,← nsmul_eq_mul] at he
    have eq : c (hu.tate x) = (p^m : ℕ) • (s • c x) := he
    rw [eq,hx,← Nat.cast_smul_eq_nsmul F,Nat.cast_pow,smul_comm s,pow_add (p : F) m r,mul_smul]

theorem clear_pi (v : n → F) : ∃ (r : ℕ) (x : Y), c x = π₀^r • v := by
  obtain ⟨r,x,hx⟩ := clear_p p a e v
  refine ⟨Coeff.e p a * r,((u⁻¹).val)^r • x,?_⟩
  have eq : (u⁻¹).val * (p : O) = ϖ^(Coeff.e p a) := by
    have hr : ϖ^(Coeff.e p a) * (u).val = p := (Coeff.ramified p a).choose_spec
    rw [← hr,mul_comm, mul_assoc,Units.mul_inv,mul_one]
  have hf := congrArg ι eq
  rw [map_mul,map_natCast,map_pow,Cyclo.integral_pi] at hf
  rw [order_smul,map_pow,hx,← mul_smul,← mul_pow,hf,pow_mul (ζ-1) (Coeff.e p a) r]

end QADuality.Comparison
#print axioms QADuality.Comparison.order_smul
#print axioms QADuality.Comparison.clear_p
#print axioms QADuality.Comparison.clear_pi
