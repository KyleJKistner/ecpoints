import Bridge.SignedRank
import Bridge.CorankTransfer

/-!
# Every ordinary Selmer corank below a bounded signed twist

Both ways to represent an intermediate field are supported. No point
surjectivity claim is made.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 200000

namespace ECPoints.Global.NorthBridge.Signed
open Selmer KummerPreimage Primitive Bar FibreSubgroup
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Function Filter Topology
open ECPoints.PadicChart
open OAI.NumberTheory.RankCircuits.XL North

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
  (α : Additive GQ →+ Fin p.val)
local notation "A₀" => absoluteTuples E p
local notation "T₀" => absolutePrimary E p
local notation "M₀" => absoluteModule E p C
local notation "H₀" => absoluteRep E p C α
local notation "U₀" => absoluteTwist E p α
local notation "S₀" => absoluteSelWith E p C α

open ECPoints.Curve

variable (F : IntermediateField ℚ QB) [NumberField F]
  (lc : LC₁ (𝓝) (fun g => α (.ofMul g)))
  (sur : Surjective α) (ker : ∀ g : GQ, g ∈ F.fixingSubgroup ↔ α (.ofMul g) = 0)
include lc sur ker

theorem signed_subfields {r : ℕ} :
    letI := M₀
    (∀ z : S₀, C.π ^ r • z = 0) →
    ∀ D : IntermediateField ℚ QB, ∀ [NumberField D], D ≤ F →
      CorankTransfer.Stable (variety E) ℚ D := by
  let := M₀
  intro kill D _ h
  exact CorankTransfer.subfields (variety E) F
    (rank_of_signed_exponent E p C α F lc sur ker kill) D h

theorem signed_tower {r : ℕ} :
    letI := M₀
    (∀ z : S₀, C.π ^ r • z = 0) →
    ∀ D : IntermediateField ℚ F, CorankTransfer.Stable (variety E) ℚ D := by
  let := M₀
  intro kill D
  exact CorankTransfer.tower (variety E) ℚ F
    (rank_of_signed_exponent E p C α F lc sur ker kill) D

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.signed_subfields
#print axioms ECPoints.Global.NorthBridge.Signed.signed_tower
