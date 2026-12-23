import MRField.Release.QADualityPrimary
import MRField.Release.QADualityPadic
import MRField.Release.QADualityAdjoint
import MRField.Release.QADualityRosati

/-!
# Generators for Section 2, simultaneously for all twists

Each side has one ambient representative at each level, valid for every
character. The equation in the reflected pairing is linear in the local
coefficient, including on p-adic scalars and the full cyclotomic order.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 7000
namespace QADuality
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open MRField Orbit MRScout MRScout.Abelian MRScout.Lattice
open scoped Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize

variable {k K : Type} [Field k] [Field K] [Algebra k K] (A : SAV.AbVar k)
    {p a : ℕ} [hp : Fact p.Prime]
local notation "V" => Change.fibre A p a K
local notation "X" => Tors A p a K
local notation "D" => Change.D A p a K
local notation "E" => param A p a K
local notation "G" => SAV.GK K
local notation "R" => AddMonoid.End X
local notation "Z" => Scalars.action p V

theorem killed_by_int {r : ℕ} {x : X} (hx : (E^r) x = 0) : p^r • x = 0 := by
  let h := ramified p a (pointAction A K) (1 : G →* Indices p a) (IsLocallyConstant.const _)
  exact Subtype.ext (h.killed ((Primary.killed p).mp hx))

theorem scalar_level (z : ℤ_[p]) {r : ℕ} {x : X} (hx : (E^r) x = 0) :
    Z z x = (Scalars.repr z r : R) x := Scalars.on_level z x (killed_by_int A hx)

theorem scalar_effective (z : ℤ_[p]) : Effective A (Z z) := by
  refine ⟨Scalars.central _ _,fun r => ?_⟩
  refine ⟨(Scalars.repr z r : AddMonoid.End V),natCast_mem (simultaneous A p a K) _,?_⟩
  intro x hx
  rw [scalar_level A z hx]
  rfl

/-- The same cyclotomic order as the one on the full trace kernel. -/
def order (p a : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra k K] :
    Coeff.O p a →ₐ[ℤ] AddMonoid.End (Tors A p a K) :=
  Coeff.realizes (param A p a K + 1) (Primary.restrict_poly p poly_trace)

theorem order_pi : order A p a K (Coeff.pi p a) = E :=
  (Coeff.realizes_pi _ _).trans (add_sub_cancel_right _ _)

theorem order_commute {u : R} (hu : Commute u E) (x : Coeff.O p a) :
    Commute u (order A p a K x) :=
  Coeff.commutes _ _ (hu.add_right (Commute.one_right _)) x

variable [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ]
    {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
    (j : AlgebraicClosure K →ₐ[K] ℂ)

def pairing (φ : G →* Indices p a) (hc : IsLocallyConstant φ) :=
  Primary.form (ramified p a (pointAction A K) φ hc) (Balanced.form A T j φ hc)

structure Arithmetic (u v : R) : Prop where
  left : Effective A u
  right : Effective A v
  paired (φ : G →* Indices p a) (hc : IsLocallyConstant φ) : Paired (pairing A T j φ hc) u v

namespace Arithmetic
variable {A T j} {u v w z : AddMonoid.End (Tors A p a K)}

theorem zero : Arithmetic A T j (0 : R) 0 :=
  ⟨Effective.zero,Effective.zero,fun _ _ => Paired.zero⟩

theorem one : Arithmetic A T j (1 : R) 1 :=
  ⟨Effective.one,Effective.one,fun _ _ => Paired.one⟩

theorem parameter : Arithmetic A T j E E :=
  ⟨Effective.parameter,Effective.parameter,fun _ _ => Paired.parameter⟩

theorem add (h : Arithmetic A T j u v) (b : Arithmetic A T j w z) :
    Arithmetic A T j (u+w) (v+z) :=
  ⟨h.left.add b.left,h.right.add b.right,fun φ hc => (h.paired φ hc).add (b.paired φ hc)⟩

theorem neg (h : Arithmetic A T j u v) : Arithmetic A T j (-u) (-v) :=
  ⟨h.left.neg,h.right.neg,fun φ hc => (h.paired φ hc).neg⟩

theorem mul (h : Arithmetic A T j u v) (b : Arithmetic A T j w z) :
    Arithmetic A T j (u*w) (z*v) :=
  ⟨h.left.mul b.left,b.right.mul h.right,fun φ hc => (h.paired φ hc).mul (b.paired φ hc)⟩

theorem pow (h : Arithmetic A T j u v) (n : ℕ) : Arithmetic A T j (u^n) (v^n) :=
  ⟨h.left.pow n,h.right.pow n,fun φ hc => (h.paired φ hc).pow n⟩

theorem nat (m : ℕ) : Arithmetic A T j (m : R) m := by
  induction m with
  | zero => rw [Nat.cast_zero]; exact zero
  | succ n ih => rw [Nat.cast_succ]; exact ih.add one

theorem int (m : ℤ) : Arithmetic A T j (m : R) m := by
  cases m with
  | ofNat n => simpa using (nat (A := A) (T := T) (j := j) (p := p) (a := a) n)
  | negSucc n => simpa using (nat (A := A) (T := T) (j := j) (p := p) (a := a) (n+1)).neg

theorem padic (x : ℤ_[p]) : Arithmetic A T j (Z x) (Z x) := by
  refine ⟨scalar_effective _ _,scalar_effective _ _,fun φ hc =>
    ⟨Scalars.central _ _,Scalars.central _ _,?_⟩⟩
  intro r y z hy hz
  rw [scalar_level A x hy,scalar_level A x hz]
  exact (Paired.nat (J := pairing A T j φ hc) _).move r _ _ hy hz

-- As in MRField.Coefficient, make the chosen rational algebra structure explicit.
local instance rationalCyclotomic (d : ℕ) :
    IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) := by
  apply Eq.mpr (congrArg (fun S : Algebra ℚ (CyclotomicField d ℚ) =>
    @IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) _ _ S)
    (Subsingleton.elim (inferInstance : Algebra ℚ (CyclotomicField d ℚ)) (CyclotomicField.algebra d ℚ)))
  infer_instance

open Polynomial in
theorem cyclotomic (x : Coeff.O p a) :
    Arithmetic A T j (order A p a K x) (order A p a K x) := by
  obtain ⟨q,rfl⟩ := (Coeff.primitive p a).integralPowerBasisOfPrimePow.exists_eq_aeval' x
  rw [Coeff.basis_gen]
  have root : order A p a K (Coeff.z p a) = E+1 := Coeff.realizes_z _ _
  induction q using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add];exact hf.add hg
  | monomial i c =>
    rw [aeval_monomial,map_mul,map_pow,AlgHom.commutes,root,algebraMap_int_eq]
    have h : Arithmetic A T j (E+1) (E+1) := parameter.add one
    have e := (int (A := A) (T := T) (j := j) (p := p) (a := a) c).mul (h.pow i)
    rwa [(Int.cast_commute c ((E+1)^i)).symm.eq] at e

theorem of_period (hT : T.Positive) (f g : group A ⟶ group A)
    (h : PeriodAdjoint A T hT f g) :
    Arithmetic A T j (geometric A p a K f) (geometric A p a K g) := by
  have hf := Effective.geom (p := p) (a := a) (K := K) f
  have hg := Effective.geom (p := p) (a := a) (K := K) g
  refine ⟨hf,hg,fun φ hc => ⟨hf.comm,hg.comm,?_⟩⟩
  intro r x y hx hy
  exact balanced_adjoint A T hT f g j φ hc r h _ _ ((Primary.killed p).mp hx)
    ((Primary.killed p).mp hy)

/-- The second geometric operator and the integer are both constructed. -/
theorem geom_multiple (hT : T.Positive) (f : CategoryTheory.End (group A)) :
    ∃ m : ℕ, 0 < m ∧ ∃ g : CategoryTheory.End (group A),
      Arithmetic A T j (m • geometric A p a K f) (geometric A p a K g) := by
  obtain ⟨m,hm,g,adj⟩ := Rosati.exists_adjoint A T hT f
  refine ⟨m,hm,g,?_⟩
  rw [← map_nsmul]
  exact of_period hT _ _ adj

end Arithmetic
end QADuality
#print axioms QADuality.scalar_effective
#print axioms QADuality.Arithmetic.padic
#print axioms QADuality.Arithmetic.cyclotomic
#print axioms QADuality.Arithmetic.of_period
#print axioms QADuality.Arithmetic.geom_multiple
