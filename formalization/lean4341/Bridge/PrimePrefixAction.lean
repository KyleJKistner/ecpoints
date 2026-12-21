import Bridge.PrimeOldStage
import Selmer.FrameCharacter

/-!
# Twisting the actual residual representation over the prefix algebra

The only character required is a locally constant unitary lift of
one. The map to the residual columns, the multiplier and the equality
on all unchanged places are consequences.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical

open Selmer.ContinuousFibre
open Selmer.ResidualRows
open Selmer.Frobenius

open Selmer.LocalQuotient Selmer.ActionSwitch
open Selmer.KummerAction Selmer.OldPrimes
open ECPoints.Curve ECPoints.Global.NorthBridge
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open scoped ECPoints.Tate

namespace Prefix
open Selmer.ProjectiveTables Selmer.SwitchRing Selmer.SwitchRing.Frame Normalize Matrix

open Marked.FieldModel


open DualNumber TrivSqZeroExt Selmer.SwitchRing.Frame.Arithmetic
variable {p : Nat.Primes} {R : Type} [CommRing R] [Algebra (ZMod p) R] [StarRing R]
  {Γ : Type} [Group Γ]
  (μ : Γ →* Module.End (ZMod p) (Leaf p))
  (σ : R →ₐ[ZMod p] ZMod p)
  (θ : Γ →* R)

abbrev matrix : Γ →* Matrix Two Two R :=
  (algebraMap (ZMod p) R).mapMatrix.toMonoidHom.comp
    (LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp μ)

abbrev extend := SwitchRing.twist (matrix μ) θ

omit [StarRing R] in
theorem apply (g : Γ) (x : Two → R) :
    extend μ θ g x = θ g •
      ((LinearMap.toMatrix' (μ g)).map (algebraMap (ZMod p) R) *ᵥ x) := rfl

omit [StarRing R] in
theorem lc {N : Γ → Filter Γ} (hμ : LC₁ N μ) (hθ : LC₁ N θ) :
    LC₁ N (extend μ θ) := by
  intro g
  exact ((hμ g).and (hθ g)).mono fun j h => LinearMap.ext fun x => by
    rw [apply,apply,show μ j = μ g from h.1,show θ j = θ g from h.2]

omit [StarRing R] in
theorem reduction (hθ : ∀ g, σ (θ g) = 1) (g : Γ) (x : Two → R) :
    reduce σ (extend μ θ g x) = μ g (reduce σ x) := by
  let f := σ.toRingHom
  let u := LinearMap.toMatrix' (μ g)
  have h : (u.map (algebraMap (ZMod p) R)).map f = u :=
    Matrix.ext fun a b => σ.commutes _
  rw [apply,← LinearMap.toMatrix'_mulVec (μ g)]
  change (mapVector f) (θ g • _) = u *ᵥ (f ∘ x)
  rw [LinearMap.map_smulₛₗ,show f (θ g) = 1 from hθ _,one_smul]
  exact (funext (f.map_mulVec (u.map (algebraMap (ZMod p) R)) x)).trans
    (congrArg (· *ᵥ (f ∘ x)) h)

omit [StarRing R] in
theorem unchanged (g : Γ) (hθ : θ g = 1) (x : Leaf p) :
    Read.inc (ZMod p) R (μ g x) = extend μ θ g (Read.inc (ZMod p) R x) := by
  rw [apply,hθ,one_smul,← LinearMap.toMatrix'_mulVec (μ g)]
  exact funext ((algebraMap (ZMod p) R).map_mulVec _ x)

variable {χ : Γ →* ZMod p} (det : ∀ g, LinearMap.det (μ g) = χ g)

include det in
theorem has_det : Frame.HasDet (matrix (R := R) μ)
    ((algebraMap (ZMod p) R).toMonoidHom.comp χ) := by
  intro g
  refine ⟨1,matrix μ g,by simp,fun i j => star_scalar _,(one_smul R _).symm,?_⟩
  change algebraMap (ZMod p) R (χ g) = _
  rw [← det,← LinearMap.det_toMatrix',Matrix.det_fin_two,map_sub,map_mul,map_mul]
  rfl

include det in
theorem sim (unit : ∀ g, θ g * star (θ g) = 1) (g : Γ) (x y : Two → R) :
    (form R).pair (extend μ θ g x) (extend μ θ g y) =
      algebraMap (ZMod p) R (χ g) * (form R).pair x y := by
  rw [apply,apply,Translation.Form.smul,Translation.Form.smul_right,← mul_assoc,unit,one_mul]
  exact Frame.similitude (has_det μ det) g x y

end Prefix
end ECPoints.Global.Prime.Excision
#print axioms ECPoints.Global.Prime.Excision.Prefix.lc
#print axioms ECPoints.Global.Prime.Excision.Prefix.reduction
#print axioms ECPoints.Global.Prime.Excision.Prefix.unchanged
#print axioms ECPoints.Global.Prime.Excision.Prefix.sim
