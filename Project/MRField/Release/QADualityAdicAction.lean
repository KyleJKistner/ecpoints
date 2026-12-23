import MRField.Release.QADualityAdicBasis
import MRField.Release.QADualityMarking

/-!
# The two simultaneous actions on the ordinary Tate module

The group action uses the chosen identification of algebraic closures.
The endomorphism formula is unconditional. The comparison with the
supplied system uses precisely the one-prime readings on periods.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5500
namespace QADuality.Adic
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp Filter Topology
open Matrix Groups MumfordTate MRScout.Abelian MRScout.Fields MRScout.Digits MRScout.Periods
open scoped OAI.NumberTheory.Transcendence.MumfordTate Classical
attribute [local instance] MRScout.Analytic.exponential
variable {K : IntermediateField ℚ ℂ} [NumberField K] {A : SAV.AbVar K}
    {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}
variable (ℓ : Nat.Primes)
local notation "P" => A.Point (AlgebraicClosure K)
local notation "Λ" => MRScout.Digits.L A
local notation "Y" => PTate (ℓ : ℕ) P
local notation "R" => ℚ_[ℓ]
variable (e : (n → ℤ) ≃ₗ[ℤ] MRScout.Digits.L A)
local notation "s" => Sp.pt (algebraMap K ℂ)
local notation "B" => CategoryTheory.End (group A)

theorem galois (h : Reads ℓ X e) (g : GK K) (x : Y) :
    coord ℓ e (PTate.map (A.act (absolute K g)) x) = (X.rhoAdic ℓ g).val *ᵥ coord ℓ e x := by
  apply by_periods ℓ e _ (Matrix.toLinAlgEquiv' (X.rhoAdic ℓ g).val)
  intro v
  obtain ⟨w,hw⟩ := MRScout.Digits.exists_row ℓ g v
  have he : Presents ℓ (PTate.map (A.act (absolute K g)) (periodTower ℓ v)) w :=
    fun i => (hw i).symm
  exact tendsto_nhds_unique (tends ℓ e he) (h g v w hw)

theorem geometric_read (f : B) (b : ℕ) (v : Λ) :
    on_points A f (AlgebraicClosure K) (read ℓ A b v) =
      read ℓ A b (AGp.Hom.dZ f s v) := by
  apply MRScout.Fields.faithful A
  rw [← on_points_natural]
  change on_points A f ℂ (A.map (embedding K) (period A (pow_pos ℓ.property.pos b) v)) =
    A.map (embedding K) (period A (pow_pos ℓ.property.pos b) (AGp.Hom.dZ f s v))
  rw [realization,realization]
  simp only [on_points,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply,MRScout.Division.functorial]

theorem geometric_period (f : B) (v : Λ) :
    PTate.map (on_points A f (AlgebraicClosure K)) (periodTower ℓ v) =
      periodTower ℓ (AGp.Hom.dZ f s v) :=
  PTate.ext fun b => geometric_read ℓ f b v

variable (m : (group A).Mark (Sp.pt (algebraMap K ℂ)) n) (hi : m.Integral)

omit [NumberField K] in
theorem geometric_digit (f : B) (v : Λ) :
    digits ℓ (m.int hi) (AGp.Hom.dZ f s v) =
      (QADuality.Periods.matrix A m hi f).map (algebraMap ℤ R) *ᵥ digits ℓ (m.int hi) v := by
  obtain ⟨x,rfl⟩ := (m.int hi).surjective v
  rw [← QADuality.Periods.action]
  unfold MRScout.Digits.digits
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  funext j
  simpa [Function.comp_def] using
    (algebraMap ℤ R).map_mulVec (QADuality.Periods.matrix A m hi f) x j

theorem geometric (f : B) (x : Y) :
    coord ℓ (m.int hi) (PTate.map (on_points A f (AlgebraicClosure K)) x) =
      (QADuality.Periods.matrix A m hi f).map (algebraMap ℤ R) *ᵥ coord ℓ (m.int hi) x := by
  apply by_periods ℓ (m.int hi) _ (Matrix.toLinAlgEquiv'
    ((QADuality.Periods.matrix A m hi f).map (algebraMap ℤ R)))
  intro v
  rw [geometric_period,coord_period]
  exact geometric_digit ℓ m hi f v

end QADuality.Adic
#print axioms QADuality.Adic.galois
#print axioms QADuality.Adic.geometric_read
#print axioms QADuality.Adic.geometric
