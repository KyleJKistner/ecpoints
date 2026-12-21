import Bridge.CommonHistoryMask
import Bridge.PowerIntrinsicDiagram

/-!
# Choose the coordinates before drawing the replacement tuple
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 9300

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Curve ECPoints.Global
open ECPoints.Global.RelativeVariety Residues ECPoints.Global.NorthBridge
open Selmer Selmer.Primitive Selmer.KummerPreimage Selmer.Normalize
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic Matrix
open Filter Function Topology ECPoints.PrimePowerSwitch
open scoped Classical Fin.CommRing ECPoints.Tate

variable {p : Nat.Primes} {k d m l : ℕ} {G : Type} [CommGroup G] [Fintype G]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (odd : 3 ≤ p.val)
    (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))


def originalBasis (hi : (Curve.residual E p).IsIrreducible)
    (base : MarkedExt G) (hd : dimension ℓ (family E p k odd ℓ) base = d) :
    Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k (ℓ.comp base.1))) := by
  let _ : Finite (Higher.tupleSel E p k (decode p k (ℓ.comp base.1))) :=
    ECPoints.PowerLocal.intrinsic_finite E p k (ℓ.comp base.1) odd ((MarkedData.lc base).comp ℓ)
  exact Module.finBasisOfFinrankEq (ZMod p) _
    ((ECPoints.Conductor.Primitive.dimension_eq E p k odd hi ℓ base).symm.trans hd)

namespace ProfileFactors

open Selmer.Boxes

variable {E odd ℓ}
    {D J : Type} {I : D → Type} {X L : (a : D) → I a → Type}
    [∀ a, Fintype (I a)] [Fintype J] [DecidableEq J]
    {v : ∀ a i, X a i → L a i} {mark : Draw X → MarkedExt G}
    (F : ProfileFactors E ℓ v mark)
    (s : (J → Bool) → ∀ a, (∀ i, L a i) → I a → Bool)
    (z : Pair v) (u : J ↪ I z.1)
    (hs : ∀ b, s b z.1 z.2.1 = extendBits u b)

include hs in
theorem framed_mask (hi : (Curve.residual E p).IsIrreducible)
    (hd : dimension ℓ (family E p k odd ℓ) (mark (left v z)) = d) :
    Nonempty (FramedFamily E odd ℓ (mark (left v z))
      (fun b => mark (choose v (s b) z))
      (fun j => F.variation z.1 (left v z).2 (right v z).2 (u j)) d
      (originalBasis E odd ℓ hi (mark (left v z)) hd)) := by
  let δ := F.variation z.1 (left v z).2 (right v z).2
  have h := F.paired_localSwitches z
  have h' : LocalSwitches E (ℓ.comp (mark (left v z)).1) (fun j => δ (u j)) :=
    ⟨fun j => h.quiet (u j), fun j => h.fixed (u j)⟩
  exact framed_switches E odd ℓ hi (mark (left v z)) _ _
    (fun j => F.variation_lc _ _ _ (u j)) h' (F.mask_eq s z u hs) (originalBasis E odd ℓ hi (mark (left v z)) hd)

end ProfileFactors
end ECPoints.Conductor.HaarFinite


#print axioms ECPoints.Conductor.HaarFinite.originalBasis
#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.framed_mask
