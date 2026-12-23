import MRField.Release.QADualityFraction
import MRField.Release.QADualityArithmetic

/-!
# Clearing rational idempotents in the geometric coefficient algebra

The rational ring is formed after restricting to p-primary torsion. Its
geometric subalgebra is generated over ℚₚ by actual endomorphisms and the
parameter. Each element has a multiple with a simultaneously realizable
integral adjoint. The final multiple is a parameter power on both sides.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7800
namespace QADuality
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open MRField Orbit MRScout MRScout.Abelian MRScout.Lattice
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] (A : SAV.AbVar k)
    {p a : ℕ} [hp : Fact p.Prime]
local notation "V" => Change.fibre A p a K
local notation "E" => param A p a K
local notation "R" => AddMonoid.End (Tors A p a K)
local notation "Q" => Fraction.RatRing p R
local notation "ι" => Fraction.lift p R

/-- Rational coefficient algebra. The generators are independent of all twists. -/
def generated (p a : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra k K] :
    Subalgebra ℚ_[p] (Fraction.RatRing p (AddMonoid.End (Tors A p a K))) :=
  Algebra.adjoin ℚ_[p] (Set.range (fun f : CategoryTheory.End (group A) =>
    Fraction.lift p _ (geometric A p a K f)) ∪ {Fraction.lift p _ (param A p a K)})

theorem param_mem : ι E ∈ generated A p a K :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem geom_mem (f : CategoryTheory.End (group A)) : ι (geometric A p a K f) ∈ generated A p a K :=
  Algebra.subset_adjoin (Or.inl ⟨f,rfl⟩)

theorem faithful [CharZero k] : Function.Injective ι := by
  exact Fraction.faithful (p := p) (M := V) (fun n =>
    Orbit.divide (LastStep p a) _ (SAV.PowAPI.surj A (AlgebraicClosure K) (pow_pos hp.out.pos n)))

theorem ramification :
    ∃ ε : (Coeff.O p a)ˣ, order A p a K (ε⁻¹).val * (p : R) = E ^ Coeff.e p a := by
  obtain ⟨ε,hε⟩ := Coeff.ramified p a
  refine ⟨ε,?_⟩
  have h : (ε⁻¹).val * (p : Coeff.O p a) = Coeff.pi p a ^ Coeff.e p a := by
    rw [mul_comm,← hε,mul_assoc,Units.mul_inv,mul_one]
  have e := congrArg (order A p a K) h
  rwa [map_mul,map_natCast,map_pow,order_pi] at e

variable [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ]
    {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
    (j : AlgebraicClosure K →ₐ[K] ℂ)

/-- A p-power multiple and the corresponding integral adjoint. -/
def Clears (x : Q) : Prop :=
  ∃ (m : ℕ) (u v : R), Arithmetic A T j u v ∧ ι u = (p : Q)^m * x

namespace Clears
variable {A T j} {x y : Fraction.RatRing p (AddMonoid.End (Tors A p a K))}

theorem of_integral {u v : R} (h : Arithmetic A T j u v) : Clears A T j (ι u) :=
  ⟨0,u,v,h,by rw [pow_zero,one_mul]⟩

theorem add (hx : Clears A T j x) (hy : Clears A T j y) : Clears A T j (x+y) := by
  obtain ⟨m,u,v,h,hu⟩ := hx
  obtain ⟨n,w,z,b,hw⟩ := hy
  have h₁ := (Arithmetic.nat (T := T) (j := j) (p := p) (a := a) (p^n)).mul h
  have h₂ := (Arithmetic.nat (T := T) (j := j) (p := p) (a := a) (p^m)).mul b
  refine ⟨m+n,_,_,h₁.add h₂,?_⟩
  rw [map_add,map_mul,map_mul,map_natCast,map_natCast,Nat.cast_pow,Nat.cast_pow,hu,hw,
    ← mul_assoc,← mul_assoc,← pow_add,← pow_add,Nat.add_comm n m,mul_add]

theorem mul (hx : Clears A T j x) (hy : Clears A T j y) : Clears A T j (x*y) := by
  obtain ⟨m,u,v,h,hu⟩ := hx
  obtain ⟨n,w,z,b,hw⟩ := hy
  refine ⟨m+n,_,_,h.mul b,?_⟩
  rw [map_mul,hu,hw,mul_assoc,← mul_assoc x,((Nat.cast_commute p x).pow_left n).symm.eq,
    pow_add (p : Q) m n,mul_assoc,mul_assoc]

theorem scalar (z : ℚ_[p]) : Clears A T j (algebraMap ℚ_[p] Q z) := by
  obtain ⟨m,b,e⟩ := Fraction.denominator z
  refine ⟨m,_,_,Arithmetic.padic b,?_⟩
  change ι (algebraMap ℤ_[p] R b) = _
  rw [AlgHom.commutes,IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] Q,e,map_mul,map_pow,
    map_natCast]

theorem geometric_end (hT : T.Positive) (f : CategoryTheory.End (group A)) :
    Clears A T j (ι (geometric A p a K f)) := by
  obtain ⟨m,hm,g,hg⟩ := Arithmetic.geom_multiple (j := j) (p := p) (a := a) hT f
  have nz : (m : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have q : ι (m • geometric A p a K f) =
      algebraMap ℤ_[p] Q (m : ℤ_[p]) * ι (geometric A p a K f) := by
    rw [map_natCast,map_nsmul,nsmul_eq_mul]
  refine ⟨(m : ℤ_[p]).valuation,_,_,(Arithmetic.padic ((PadicInt.unitCoeff nz)⁻¹).val).mul hg,?_⟩
  exact Fraction.remove_unit nz q

theorem of_mem (hT : T.Positive) (hx : x ∈ generated A p a K) : Clears A T j x := by
  unfold generated at hx
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with ⟨f,rfl⟩|h
    · exact geometric_end hT f
    · rw [Set.mem_singleton_iff] at h
      subst x
      exact of_integral Arithmetic.parameter
  | algebraMap z => exact scalar z
  | add _ _ _ _ h k' => exact h.add k'
  | mul _ _ _ _ h k' => exact h.mul k'

/-- Correct the unit in the ramification equation. Dropping it would
produce the wrong quadratic equation for a scaled projector. -/
theorem parameter (hx : Clears A T j x) :
    ∃ (m : ℕ) (u v : R), Arithmetic A T j u v ∧ ι u = (ι E)^(Coeff.e p a * m) * x := by
  obtain ⟨m,u,v,h,hu⟩ := hx
  obtain ⟨ε,hε⟩ := ramification (p := p) (a := a) (K := K) A
  refine ⟨m,_,_,((Arithmetic.cyclotomic (ε⁻¹).val).pow m).mul h,?_⟩
  have hc := (Nat.cast_commute p (order A p a K (ε⁻¹).val)).symm
  rw [map_mul,hu,← mul_assoc,← map_natCast ι p,← map_pow ι _ m,← map_mul ι,
    ← hc.mul_pow,hε,map_pow,map_pow,← pow_mul]

end Clears

omit [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ] in
/-- Descend a rational projection equation before applying the tower argument. -/
theorem descend_square [CharZero k] {x : Q} (id : IsIdempotentElem x)
    {l : ℕ} {u : R} (hc : Commute u E) (e : ι u = (ι E)^l*x) :
    u*u = E^l*u := by
  apply faithful A
  have h : ι u * x = ι u := by rw [e,mul_assoc,id.eq]
  rw [map_mul,map_mul,map_pow]
  calc
    _ = ι u * ((ι E)^l*x) := congrArg (ι u * ·) e
    _ = _ := by rw [← mul_assoc,((hc.map ι).pow_right l).eq,mul_assoc,h]

end QADuality
#print axioms QADuality.faithful
#print axioms QADuality.ramification
#print axioms QADuality.Clears.of_mem
#print axioms QADuality.Clears.parameter
#print axioms QADuality.descend_square
