import MRField.Release.QADualityEmbedding
import MRField.Release.QADualityCommon
import MRField.Release.QADualityTate
import MRField.Release.QADualityCoefficient

/-!
# Common integral and rational actions in the marked trace coordinates

The two actions agree on effective integral operators. Compare a
rational operator by clearing one common denominator for the operator
and its matrix. Faithfulness on the primary group and torsion-freeness
on the marked space allow us to remove that denominator.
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
local notation "X₀" => Tors A p a K
local notation "U" => AddMonoid.End X₀
local notation "E" => param A p a K
local notation "S" => Module.End F (n → F)
local notation "Q" => Fraction.RatRing p U
local notation "ι" => Fraction.lift p U
local notation "c" => embed p a e

def joint : Compatible U S where
  rel u M := ∃ h : Effective A u, ∀ x, c (h.tate x) = M (c x)
  zero := by
    refine ⟨Effective.zero,fun x => ?_⟩
    exact map_zero c
  one := ⟨Effective.one,fun _ => rfl⟩
  add := by
    rintro x y M N ⟨h,he⟩ ⟨k,ke⟩
    refine ⟨h.add k,fun z => ?_⟩
    exact (map_add c (h.tate z) (k.tate z)).trans (congrArg₂ (· + ·) (he z) (ke z))
  mul := by
    rintro x y M N ⟨h,he⟩ ⟨k,ke⟩
    refine ⟨h.mul k,fun z => ?_⟩
    exact (he (k.tate z)).trans (congrArg M (ke z))

local notation "J" => joint p a e

def agrees := (J).Common p (ι).toRingHom

omit [DecidableEq n] [Fintype n] in
theorem descend {u : U} {M : S} (hu : Effective A u)
    (h : agrees p a e (ι u) M) (y : Y) : c (hu.tate y) = M (c y) := by
  obtain ⟨m,hm⟩ := Compatible.Common.clear (C := J) (p := p) («ι» := (ι).toRingHom)
    (u := u) (a := M) h (faithful A)
  obtain ⟨h',e'⟩ := hm
  have hz := e' y
  change c ((p^m) • hu.tate y) = (p^m) • M (c y) at hz
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul F,← Nat.cast_smul_eq_nsmul F] at hz
  have ne : ((p^m : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hp.out.pos m).ne'
  have he := congrArg (((p^m : ℕ) : F)⁻¹ • ·) hz
  rwa [inv_smul_smul₀ ne,inv_smul_smul₀ ne] at he

omit [DecidableEq n] [Fintype n] in
theorem parameter_action :
    agrees p a e (ι E) (algebraMap F S (ζ-1)) := by
  apply Compatible.Common.integral (C := J) (p := p) («ι» := (ι).toRingHom) (u := E)
  refine ⟨Effective.parameter,fun x => ?_⟩
  have h : (Effective.parameter (A := A) (p := p) (a := a) (K := K)).tate x = ϖ • x := by
    apply Subtype.ext
    funext b
    exact (pi_smul _).symm
  rw [h]
  exact parameter p a e x

omit [DecidableEq n] [Fintype n] in
theorem scalar_action (z : ℤ_[p]) :
    (J).rel (Scalars.action p V z) (algebraMap F S (algebraMap ℚ_[p] F z)) := by
  have h : Effective A (Scalars.action p V z) := scalar_effective A z
  refine ⟨h,fun x => ?_⟩
  have step (b : ℕ) : (h.tate x).val b = Scalars.repr z b • x.val b :=
    congrArg Subtype.val (scalar_level A z (Trace.digit_killed A x b))
  change Regular.array p a f₀ (Cofinal.rows (h.tate x)) =
    (algebraMap ℚ_[p] F (z : ℚ_[p])) • c x
  rw [Cofinal.padic x _ z step,Regular.array_scalar p a f₀ (PTate.scale z)
    (z : ℚ_[p]) (Adic.coord_scale ℓ e z)]
  exact (IsScalarTower.algebraMap_smul F (z : ℚ_[p]) (c x)).symm

end QADuality.Comparison
#print axioms QADuality.Comparison.joint
#print axioms QADuality.Comparison.descend
#print axioms QADuality.Comparison.parameter_action
#print axioms QADuality.Comparison.scalar_action
