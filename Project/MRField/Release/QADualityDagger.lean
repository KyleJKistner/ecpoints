import MRField.Release.QADualityExpansion
import MRField.Release.QADualityCoefficient

/-!
# The rational adjoint relation

Use one positive integer to clear both maps. Retaining both directions
of the adjoint relation allows us to compare arbitrary products, even
when the polarization degree is divisible by p.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 6400
namespace QADuality
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open MRField Orbit MRScout MRScout.Abelian MRScout.Lattice
open scoped Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] [Algebra K ℂ]
    [IsScalarTower k K ℂ] (A : SAV.AbVar k)
    {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
    (j : AlgebraicClosure K →ₐ[K] ℂ) {p a : ℕ} [hp : Fact p.Prime]
local notation "G" => SAV.GK K
local notation "V" => Change.fibre A p a K
local notation "X" => Tors A p a K
local notation "E" => param A p a K
local notation "R" => AddMonoid.End X
local notation "Q" => Fraction.RatRing p R
local notation "ι" => Fraction.lift p R
local notation "F" => Cyclo.L p a
local notation "λ₀" => coefficient A p a K
local notation "κ" => evaluate A p a K
local notation "B" => CategoryTheory.End (group A)


def Dagger (x y : Q) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ u v : R, Arithmetic A T j u v ∧ Arithmetic A T j v u ∧
    ι u = n • x ∧ ι v = n • y

namespace Dagger
variable {A T j}
    {u v : AddMonoid.End (Tors A p a K)}
    {x y z w : Fraction.RatRing p (AddMonoid.End (Tors A p a K))}


theorem integral (h : Arithmetic A T j u v) (k' : Arithmetic A T j v u) :
    Dagger A T j (ι u) (ι v) :=
  ⟨1,one_pos,u,v,h,k',by rw [one_smul],by rw [one_smul]⟩

theorem symm (h : Dagger A T j x y) : Dagger A T j y x := by
  obtain ⟨n,hn,u,v,hu,hv,eu,ev⟩ := h
  exact ⟨n,hn,v,u,hv,hu,ev,eu⟩

theorem zero : Dagger A T j (0 : Q) 0 := by
  rw [← map_zero ι]
  exact integral Arithmetic.zero Arithmetic.zero

theorem one : Dagger A T j (1 : Q) 1 := by
  rw [← map_one ι]
  exact integral Arithmetic.one Arithmetic.one

theorem parameter : Dagger A T j (ι E) (ι E) :=
  integral Arithmetic.parameter Arithmetic.parameter

omit [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ] in
private theorem clear (n m : ℕ) (x : Q) : m • n • x = (n*m) • x := by
  rw [← mul_smul,Nat.mul_comm]

theorem add (h : Dagger A T j x y) (k' : Dagger A T j z w) :
    Dagger A T j (x+z) (y+w) := by
  obtain ⟨n,hn,u,v,hu,hv,eu,ev⟩ := h
  obtain ⟨m,hm,r,s,hr,hs,er,es⟩ := k'
  refine ⟨n*m,Nat.mul_pos hn hm,m • u + n • r,m • v + n • s,
    (hu.multiple m).add (hr.multiple n),(hv.multiple m).add (hs.multiple n),?_,?_⟩
  · rw [map_add,map_nsmul,map_nsmul,eu,er,clear,← mul_smul,smul_add]
  · rw [map_add,map_nsmul,map_nsmul,ev,es,clear,← mul_smul,smul_add]

omit [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ] in
private theorem product (n m : ℕ) (x z : Q) : (n • x) * (m • z) = (n*m) • (x*z) := by
  rw [smul_mul_assoc,mul_smul_comm,mul_smul]

theorem mul (h : Dagger A T j x y) (k' : Dagger A T j z w) :
    Dagger A T j (x*z) (w*y) := by
  obtain ⟨n,hn,u,v,hu,hv,eu,ev⟩ := h
  obtain ⟨m,hm,r,s,hr,hs,er,es⟩ := k'
  refine ⟨n*m,Nat.mul_pos hn hm,u*r,s*v,hu.mul hr,hs.mul hv,?_,?_⟩
  · rw [map_mul,eu,er,product]
  · rw [map_mul,es,ev,product,Nat.mul_comm]

theorem pow (h : Dagger A T j x y) (n : ℕ) : Dagger A T j (x^n) (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact one
  | succ n ih => rw [pow_succ,pow_succ' y];exact ih.mul h

omit [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ] in
private theorem cancel {n : ℕ} (hn : 0 < n) (e : n • y = n • z) : y = z := by
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p],← Nat.cast_smul_eq_nsmul ℚ_[p]] at e
  have hn' : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have eq := congrArg ((n : ℚ_[p])⁻¹ • ·) e
  rwa [inv_smul_smul₀ hn',inv_smul_smul₀ hn'] at eq

theorem unique (hT : T.Positive) (h : Dagger A T j x y) (k' : Dagger A T j x z) : y = z := by
  let : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨n,hn,u,v,hu,_,eu,ev⟩ := h
  obtain ⟨m,hm,r,s,hr,_,er,es⟩ := k'
  have e : m • u = n • r := by
    apply faithful A
    rw [map_nsmul,map_nsmul,eu,er,clear,← mul_smul]
  have h' := hu.multiple m
  rw [e] at h'
  have eq := congrArg ι (h'.unique hT (hr.multiple n))
  rw [map_nsmul,map_nsmul,ev,es,clear,← mul_smul] at eq
  exact cancel (Nat.mul_pos hn hm) eq

theorem realizes (hT : T.Positive) (h : Dagger A T j (ι u) y) (k' : Arithmetic A T j u v) :
    ι v = y := by
  let : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨n,hn,r,s,hr,_,er,es⟩ := h
  have e : r = n • u := faithful A (er.trans (map_nsmul ι _ _).symm)
  rw [e] at hr
  rw [hr.unique hT (k'.multiple n),map_nsmul] at es
  exact cancel hn es

end Dagger
end QADuality
#print axioms QADuality.Dagger.add
#print axioms QADuality.Dagger.mul
#print axioms QADuality.Dagger.unique
#print axioms QADuality.Dagger.realizes
