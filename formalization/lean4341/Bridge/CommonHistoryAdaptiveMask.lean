import Bridge.CommonHistoryAdaptiveLabel
import Bridge.HaarFiniteMask

/-!
# Masked redraws inside a marked record
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7100

namespace ECPoints.Exclusion.Pair
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame Filter Topology
open ECPoints.PowerLocal.Box
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {I : Type}
  {S : PrimeSet} {X Y : ℝ} {p : Nat.Primes} {n : ℕ}


open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Global.NorthBridge
open FrobeniusAverage
namespace Sites

open PairSchedule PairSchedule.Adaptive
open ECPoints.Global.RelativeVariety.Residues
open scoped ECPoints.Tate
variable {m l r : ℕ}
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (move : ℕ → Prop)

variable (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (a : ↥(MarkedSpace G X))
local notation "m₀" => markedCoordinates p hp hG a
local notation "x₀" => reduced T (m₀)
local notation "B₀" => retained E p (x₀)




variable (u : TrialSlots m l r ↪ ↥(occupied X (reduced T (markedCoordinates p hp hG a))))
local notation "S₀" => (Union.union (Singleton.singleton p) T : PrimeSet)
local notation "O₀" => tuple E p k ℓ move T hp hG a

local notation "C₀" => code E p k ℓ (B₀) move
local notation "L₀" => label (C₀) X (x₀)
variable (ready : BoxReady X (reduced T (markedCoordinates p hp hG a)))
local notation "box₀" => ofSample X (x₀) (L₀) ready.large ready.simple ready.budget

/-- The original tuple in the product cell. -/
def rowOrigin : O₀ := fun i => ⟨observed p T hp hG a i,original_mem E p k ℓ move T hp hG a i⟩

/-- Replace precisely the embedded trial slots whose bit is true. -/
def rowMask (x : O₀) (bits : TrialSlots m l r → Bool) : O₀ :=
  Selmer.Exposure.pick (extendBits u bits) (rowOrigin E p k ℓ move T hp hG a) x

include ready in
def rowMark (x : O₀) (bits : TrialSlots m l r → Bool) : ↥(MarkedSpace G X) :=
  ((redrawEquiv E p k ℓ move T hp hG a ready)
    (rowMask E p k ℓ move T hp hG a u x bits)).val

include ready

theorem rowOrigin_build :
    (box₀).build (rowOrigin E p k ℓ move T hp hG a) = (x₀) := by
  have ht : ∀ i, (L₀) i (occupant X (x₀) i) (Split.value (x₀) (occupant X (x₀) i)) :=
    fun _ => rfl
  refine Eq.trans (congrArg (box₀).build ?_)
    (build_original X (x₀) (L₀) ready.large ready.simple ready.budget ht)
  funext i
  exact Subtype.ext (original_pair X (x₀) (L₀) ready.large ready.simple ready.budget ht i).symm

theorem row_redrawn (x : O₀) :
    ((redrawEquiv E p k ℓ move T hp hG a ready) x).val.val.val =
      (redrawn T (m₀) ((box₀).build x)).val := by rfl

end Sites
end ECPoints.Exclusion.Pair
