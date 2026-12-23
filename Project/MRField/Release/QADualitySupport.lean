import MRField.Release.QADualityTransfer
import MRField.Release.QADualityScaling
import MRField.Release.QADualityExpansion
import MRField.Release.QADualitySelect

/-!
# Nonzero projected point classes on opposite twists

The finite family comes from the scaled primary projections, before
specifying the point. We transfer vanishing on the inverse fixed group
to vanishing on the direct fixed group, for the same coefficients.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8500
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
variable {A T j} {hT : T.Positive} {u v : AddMonoid.End (Tors A p a K)}
    {x : Fraction.RatRing p (AddMonoid.End (Tors A p a K))}
    (φ : SAV.GK K →* Indices p a) (hc : IsLocallyConstant φ)
local notation "τ" => Change.model A φ hc
local notation "σ" => Change.model A φ⁻¹ (Reflect.locally φ hc)
local notation "r₀" => ramified p a (pointAction A K) φ hc
local notation "r₁" => ramified p a (pointAction A K) φ⁻¹ (Reflect.locally φ hc)
local notation "D" => Change.D A p a K

namespace IntegralPair
variable {U W : AddMonoid.End (Change.fibre A p a K)}

theorem natural (h : IntegralPair A T j hT U W) (n : ℕ) :
    IntegralPair A T j hT (n • U) (n • W) := by
  induction n with
  | zero => simp only [nsmul_eq_mul,Nat.cast_zero,zero_mul]; exact zero
  | succ n ih => rw [succ_nsmul,succ_nsmul]; exact ih.add h

theorem integer (h : IntegralPair A T j hT U W) (n : ℤ) :
    IntegralPair A T j hT (n • U) (n • W) := by
  cases n with
  | ofNat n => simpa using h.natural n
  | negSucc n => rw [negSucc_zsmul,negSucc_zsmul]; exact (h.natural (n+1)).neg

theorem linear {I : Type} [Fintype I] {Y Z : I → AddMonoid.End V}
    (h : ∀ i, IntegralPair A T j hT (Y i) (Z i)) (b : I → ℤ) :
    IntegralPair A T j hT (Fixed.linear Y b) (Fixed.linear Z b) := by
  classical
  unfold Fixed.linear
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ((h i).integer _).add ih

end IntegralPair

variable [Module.Finite ℤ (Change.model A φ hc).fixed]
    [Module.Finite ℤ (Change.model A φ⁻¹ (Reflect.locally φ hc)).fixed]

theorem Blend.reflect (h : Blend ℤ_[p] (restrictRing p V) (IntegralPair A T j hT) u v)
    (hv : Fixed.Invisible r₁ v) : Fixed.Invisible r₀ u := by
  obtain ⟨I,fi,U,W,c,t,rfl,rfl⟩ := h.family
  have st (i : I) : Preserves A φ hc (U i) := (t i).left φ hc
  have st' (i : I) : Preserves A φ⁻¹ (Reflect.locally φ hc) (W i) := (t i).right _ _
  let : CharZero k := (algebraMap k ℂ).charZero
  have sur : Function.Surjective D := (r₀).surj
    (Orbit.divide (LastStep p a) p (SAV.PowAPI.surj A (AlgebraicClosure K) hp.out.pos))
  exact Fixed.reflect r₀ U (fun i => (st i).stable) (fun i => (st i).comm) c r₁ W
    (fun i => (st' i).stable) (fun i => (st' i).comm)
    (fun b => (IntegralPair.linear t b).reflect φ hc) sur hv

theorem Arithmetic.reflect (hT : T.Positive) (h : Arithmetic A T j u v)
    (hu : ι u ∈ generated A p a K)
    (hv : Fixed.Invisible r₁ v) : Fixed.Invisible r₀ u := by
  obtain ⟨m,ex⟩ := expansion_of_arithmetic hT h hu
  exact Fixed.cancel r₀ h.left.comm m (ex.reflect φ hc (Fixed.scale r₁ hv (p^m)))

theorem Projection.support (P : Projection A T j x) (hT : T.Positive)
    (hx : x ∈ generated A p a K) (Z : Division τ D) (n : ℕ)
    (hz : VisibleAt φ hc Z P.first.e n) :
    ∃ (W : Division σ D) (m : ℕ),
      VisibleAt φ⁻¹ (Reflect.locally φ hc) W P.second.e m := by
  by_contra! h
  have hv : Fixed.Invisible r₁ P.second.e := fun W m => Classical.not_not.mp (h W m)
  obtain ⟨q,ex⟩ := P.expansion hT hx
  exact hz (Fixed.cancel r₀ P.arithmetic.left.comm q
    (ex.reflect φ hc (Fixed.scale r₁ hv (p^q))) Z n)

end QADuality
#print axioms QADuality.IntegralPair.linear
#print axioms QADuality.Blend.reflect
#print axioms QADuality.Arithmetic.reflect
#print axioms QADuality.Projection.support
