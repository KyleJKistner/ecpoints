-- Adapted from Yao Xu's Bridge/GaloisMatrix.lean (Apache-2.0).
-- Construct a suitable basis from FormsBasis, without a preferred Betti base change.
import MRField.Release.MRGeometry.FiberDual
import MRField.Release.MRGeometry.Matrix
import MRField.Release.MRGeometry.Xu.MatrixAction
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys

/-! # Only the existence of a matrix basis is needed -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6900
namespace MRGeometry.Fiber
open AlgebraicGeometry Module Matrix
open OAI.NumberTheory.Transcendence
open MumfordTate Deep MumfordTateAbelian
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
open scoped OAI.NumberTheory.Transcendence.MumfordTate

variable {n : Type} [DecidableEq n] [Fintype n]

theorem choose_basis {R V J : Type} {U : Type*} [Field R] [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] {v : n → U} (h : FormsBasis R v)
    (D : U ≃ₗ[R] Dual R V) (T : J → V ≃ₗ[R] V) (M : J → GL n R)
    (act : ∀ j, ∃ w : n → U, Expresses (M j).val w v ∧
      ∀ i, D (w i) = (T j).dualMap (D (v i))) :
    ∃ b : Basis n R (Dual R V), ∀ j, pullMatrix b (T j) = M j := by
  let b := h.basis.map D
  have hb (i : n) : D (v i) = b i := by rw [show b = h.basis.map D from rfl,
    Basis.map_apply,FormsBasis.coe_basis]
  refine ⟨b, fun j => ?_⟩
  obtain ⟨w,hw,he⟩ := act j
  exact matrix_eq_of_expresses_map b (T j).dualMap D.toLinearMap v w (M j) hw hb
    (fun i => (he i).trans (congrArg (fun z => (T j).dualMap z) (hb i)))

variable {K : IntermediateField ℚ ℂ} [NumberField K] {g : ℕ}
    (A : AbelianScheme g (Sp K)) (ℓ : Nat.Primes) [ArtinKit]

theorem exists_basis (r : (cell A).Frames (complexEmbedding K) 1 n) (pp : PP) :
    ∃ b : Basis n ℚ_[ℓ] (Dual ℚ_[ℓ] (RationalTate A ℓ)),
      ∀ σ : GK K, pullMatrix b (tateAction A ℓ σ⁻¹) = (r.sys pp K).rhoAdic ℓ σ := by
  refine choose_basis (r.b.formsBasis.map_bc ((cell A).isBC_geomEtLift (algebraicEmbedding K) ℓ 1))
    (transport A ℓ) (fun σ : GK K => tateAction A ℓ σ⁻¹) ((r.sys pp K).rhoAdic ℓ) ?_
  intro σ
  have h : ∀ a, σ.val ((algebraicEmbedding K).lift a) = (algebraicEmbedding K).lift a :=
    DFunLike.congr_fun (LandsIn.gal (algebraicEmbedding K) σ LandsIn.val)
  rw [Cell.Frames.sys_rhoAdic]
  exact ⟨_,(cell A).expresses_etTrans ℓ (algebraicEmbedding K) (algebraicEmbedding K)
    (σ := σ.val) h r.b r.b,fun i => action A ℓ σ h _⟩

end MRGeometry.Fiber
#print axioms MRGeometry.Fiber.choose_basis
#print axioms MRGeometry.Fiber.exists_basis
