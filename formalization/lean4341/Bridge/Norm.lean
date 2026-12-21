import Bridge.Integral
import Selmer.FrameNormSigned

/-!
# The archived simultaneous presentation applied to a rational elliptic curve

The coefficient ring, characters and arithmetic premises in Presentations
stay explicit. The untwisted lattice and pairing are constructed here.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 150000
namespace ECPoints.Tate

open OAI.NumberTheory.RankCircuits.XL North
open Selmer KummerPreimage KummerPreimage.Tower Primitive
open Selmer.SwitchRing.Frame Arithmetic
open Filter WeierstrassCurve Additive
open scoped Topology

scoped instance residueStar (n : ℕ) : StarRing (ZMod n) := starRingOfComm
scoped instance residueTrivial (n : ℕ) : TrivialStar (ZMod n) := ⟨fun _ => rfl⟩

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
variable {J : Type} [CommRing J] [StarRing J] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {m r : ℕ} (C : Cyclo.Data J (ZMod p) p.val) (hm : 0 < m)
  (complete : Complete C.π) (χ : Additive GQ →+ Fin p.val)
  (ψ : ι → Additive GQ →+ Fin p.val) (lc : LC₁ (𝓝) (fun g => χ (ofMul g)))
  (bound : m ≤ (p.val-1)*r)

theorem simultaneous :
    let D₀ := data E p
    letI := tupleModule C D₀.prime (Geom E)
    let U := tupleModel C D₀.prime (Geom E)
    let D := pointData (U.plain D₀ complete) χ lc
    let f := D₀.coefficient C complete
    let a := baseline C χ (baseMatrices D₀.action D₀.basis f)
    (∀ e act, TupleTransport C D₀ complete χ ψ lc U a e act) ∧
    Presentations C hm D₀.basis D₀.action (character p) f χ ψ D (U.columns D₀ complete) bound
      (D₀.multiplier C f r (character p)) (D₀.multiplier_reduce C f r (character p) bound) :=
  norm_family C hm (data E p) complete (character p) χ ψ lc bound (levels E p)

end ECPoints.Tate
#print axioms ECPoints.Tate.simultaneous
