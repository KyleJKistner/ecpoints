import MRField.Release.QADualityActualModel
import MRField.Release.QADualityFaithful

/-!
# Rational endomorphisms commute with the geometric action

Intertwining on the trace group suffices after clearing a common
power of p because its coordinate vectors span the entire space.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6600
namespace QADuality.Comparison.Actual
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
variable (m : (group A).Mark (Sp.pt (algebraMap K ℂ)) n) (hi : m.Integral)
local notation "κ" => evaluate A p a K
local notation "φ" => Betti.marked A m hi p a
local notation "c₀" => embed p a (m.int hi)



local notation "J" => model p a e
theorem intertwine {M : S} {u : U}
    (hu : Effective A u) (d : F) (hd : d ≠ 0)
    (he : ∀ x, c (hu.tate x) = d • M (c x)) (g : SAV.GK K) :
    Commute M (J g) := by
  apply LinearMap.ext_on_range (span p a e)
  intro x
  have e' := congrArg c (hu.tate_galois g x)
  rw [he,at_point p a e,at_point p a e,he,map_smul] at e'
  have et := congrArg (d⁻¹ • ·) e'
  rw [inv_smul_smul₀ hd,inv_smul_smul₀ hd] at et
  exact et

theorem commutes (x : RationalEnd A p a) (g : SAV.GK K) :
    Commute (φ x) (model p a (m.int hi) g) := by
  obtain ⟨r,u,_,hu,hM⟩ := evaluate_action p a m hi x
  apply intertwine p a (m.int hi) hu ((p^r : ℕ) : F)
    (Nat.cast_ne_zero.mpr (pow_pos hp.out.pos r).ne') _ g
  intro z
  rw [Nat.cast_smul_eq_nsmul]
  have hz := hM z
  rw [← Nat.cast_pow,← nsmul_eq_mul] at hz
  exact hz

end QADuality.Comparison.Actual
#print axioms QADuality.Comparison.Actual.intertwine
#print axioms QADuality.Comparison.Actual.commutes

