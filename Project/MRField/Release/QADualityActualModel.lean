import MRField.Release.QADualityActualAdic
import MRField.Release.QADualityClass

/-!
# The trace representation without a comparison-system input

Extend the action on the actual Tate tower to the local coefficient
field. This provides the representation and its twist directly.
No semisimplicity or geometric commutant theorem is needed here.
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
namespace Actual
local notation "G" => SAV.GK K
local notation "τ" => Adic.actual ℓ e

def model : Representation F G (n → F) :=
  Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.toMonoidHom.comp
    ((algebraMap ℚ_[p] F).mapMatrix.toMonoidHom.comp τ)

theorem at_point (g : G) (x : Y) : c (ρ g x) = model p a e g (c x) :=
  matrix p a e (A.act g) (τ g) (fun y => (Adic.actual_eq ℓ e g y).symm) x _ (fun _ => rfl)

theorem model_eq (hc : X.ArithmeticComparison) (read : Reads ℓ X e) (g : GK K) :
    model p a e (absolute K g) = Betti.model hc p a g :=
  congrArg (fun M : Matrix n n ℚ_[p] =>
    Matrix.toLinAlgEquiv' (M.map (algebraMap ℚ_[p] F))) ((Adic.reads_iff ℓ e).mp read g)

variable (φ : SAV.GK K →* Indices p a)
local notation "χ" => character p a φ

def twist : Representation F G (n → F) where
  toFun g := χ g • model p a e g
  map_one' := by rw [map_one,map_one,one_smul]
  map_mul' g t := by rw [map_mul,map_mul,smul_mul_assoc,mul_smul_comm,mul_smul]

local notation "σ" => twist p a e φ
theorem twist_eq (hc : X.ArithmeticComparison) (read : Reads ℓ X e) :
    σ = twisted p a hc φ := by
  apply MonoidHom.ext
  intro g
  obtain ⟨g,rfl⟩ := (absolute K).surjective g
  change χ (absolute K g) • model p a e (absolute K g) =
    χ (absolute K g) • Betti.model hc p a ((absolute K).symm (absolute K g))
  rw [model_eq p a e hc read,ContinuousMulEquiv.symm_apply_apply]

theorem twisted_action (g : G) (x : Y) :
    c (QAInterp.scalar p a (φ g)⁻¹ • ρ g x) = σ g (c x) := by
  rw [rotate,at_point]
  rfl

variable (C : Piece A p a)
local notation "W" => space p a e C

theorem piece_action (g : G) (x : C.lattice) :
    c (QAInterp.scalar p a (φ g)⁻¹ • C.representation g x).val = σ g (c x.val) :=
  twisted_action p a e φ g x.val

theorem stable : RepStable σ W := by
  intro g
  suffices W ≤ (W).comap (σ g) from fun _ h => this h
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  change σ g (c x.val) ∈ W
  rw [← piece_action p a e φ C]
  exact in_space p a e C _

end Actual
end QADuality.Comparison
#print axioms QADuality.Comparison.Actual.model
#print axioms QADuality.Comparison.Actual.at_point
#print axioms QADuality.Comparison.Actual.model_eq
#print axioms QADuality.Comparison.Actual.twist_eq
#print axioms QADuality.Comparison.Actual.piece_action
#print axioms QADuality.Comparison.Actual.stable

