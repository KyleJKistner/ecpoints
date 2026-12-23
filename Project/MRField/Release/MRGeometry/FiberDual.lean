-- Based on Yao Xu's Bridge/TateRealizationAction.lean (Apache-2.0).
-- Use the composite through the geometric fiber directly and avoid the factorization.
import MRField.Release.MRGeometry.Xu.TateRealization
import MRField.Release.MRGeometry.Xu.FiberTateAction

/-! # An equivariant comparison without fixing a comparison isomorphism -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6900
set_option Elab.async false
namespace MRGeometry.Fiber
open CategoryTheory AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence
open MumfordTate
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
open OAI.AlgebraicGeometry.AbelianScheme.TateComparison
open MumfordTateAbelian MumfordTateAbelian.DivisionTorsor
open scoped OAI.NumberTheory.Transcendence.MumfordTate
variable {K : IntermediateField ℚ ℂ} [NumberField K] {g : ℕ}
    (A : AbelianScheme g (Sp K)) (ℓ : Nat.Primes)

theorem inverse_on_test (σ : GK K) (h : ∀ a, σ.val ((algebraicEmbedding K).lift a) = (algebraicEmbedding K).lift a) :
    inverseTestAutomorphism (Sp.map (algebraicEmbedding K).lift) (galoisSpectrumIso σ.val) (Cell.geom_comp σ.val h) =
      galoisTestMap σ⁻¹ := by
  apply Over.OverMorphism.ext
  rfl

theorem inverse_on_tate (σ : GK K) (h : ∀ a, σ.val ((algebraicEmbedding K).lift a) = (algebraicEmbedding K).lift a) (t : RationalTate A ℓ) :
    rationalTateTestAutomorphism A (Sp.map (algebraicEmbedding K).lift) ℓ (galoisSpectrumIso σ.val)
      (Cell.geom_comp σ.val h) t = tateAction A ℓ σ⁻¹ t :=
  congrArg (fun k : geometricTest K ⟶ geometricTest K =>
    ((Add.Tate.map ℓ (A.pointsPullback k).toAdditive).baseChange ℚ_[ℓ]) t)
    (inverse_on_test σ h)

variable [ArtinKit]

def transport : EtaleH1 A ℓ ≃ₗ[ℚ_[ℓ]] Dual ℚ_[ℓ] (RationalTate A ℓ) :=
  (cellSchemeEtale A (algebraicEmbedding K).lift ℓ 1).trans
    (fiberEtaleDual (k := qbar) A (Sp.map (algebraicEmbedding K).lift) ℓ (algebraMap qbar ℂ))

attribute [local irreducible] cellSchemeEtale fiberEtaleDual tateAction

omit [ArtinKit] in
private theorem through_fiber {R : Type*} [CommSemiring R] {U V W : Type*}
    [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W]
    (b : U ≃ₗ[R] V) (d : V ≃ₗ[R] W) (f : V → V) (q : W → W)
    {x y : U} (hb : b y = f (b x)) (hd : ∀ z, d (f z) = q (d z)) :
    (b.trans d) y = q ((b.trans d) x) :=
  (congrArg d hb).trans (hd (b x))

private theorem on_base {k : Type} [Field k] (B : AbelianScheme g (Sp k))
    (e : k →+* qbar) (p : ℕ) [Fact p.Prime] (σ : GQ) (h : ∀ a, σ (e a) = e a)
    (s : qbar →+* ℂ)
    (q : Rational.rationalTateModule B.scheme (Over.mk (Sp.map e)) p ≃ₗ[ℚ_[p]]
      Rational.rationalTateModule B.scheme (Over.mk (Sp.map e)) p)
    (hq : ∀ t, rationalTateTestAutomorphism B (Sp.map e) p (galoisSpectrumIso σ)
      (Cell.geom_comp σ h) t = q t)
    (x : ((cell B).bch (Sp.map e)).ET p 1) :
    ((cellSchemeEtale B e p 1).trans (fiberEtaleDual B (Sp.map e) p s))
      (((cell B).geomAlong σ h).pullET p 1 x) =
    q.dualMap (((cellSchemeEtale B e p 1).trans (fiberEtaleDual B (Sp.map e) p s)) x) := by
  have hb := cellSchemeEtale_geomAlong B e p 1 σ h x
  have hf := fiberEtaleDual_baseAutomorphism B (Sp.map e) p
    (galoisSpectrumIso σ) (Cell.geom_comp σ h) s q hq
  exact through_fiber (cellSchemeEtale B e p 1)
    (fiberEtaleDual B (Sp.map e) p s)
    (Et.pullQ p 1 (baseAutomorphismMap B (Sp.map e) (galoisSpectrumIso σ) (Cell.geom_comp σ h)))
    q.dualMap hb hf

theorem action (σ : GK K) (h : ∀ a, σ.val ((algebraicEmbedding K).lift a) = (algebraicEmbedding K).lift a) (x : EtaleH1 A ℓ) :
    transport A ℓ (((cell A).geomAlong σ.val h).pullET ℓ 1 x) =
      (tateAction A ℓ σ⁻¹).dualMap (transport A ℓ x) :=
  on_base A (algebraicEmbedding K).lift ℓ σ.val h (algebraMap qbar ℂ)
    (tateAction A ℓ σ⁻¹) (inverse_on_tate A ℓ σ h) x

end MRGeometry.Fiber
#print axioms MRGeometry.Fiber.inverse_on_test
#print axioms MRGeometry.Fiber.inverse_on_tate
#print axioms MRGeometry.Fiber.action
