import Bridge.CommonHistoryAdaptiveExpansion

/-!
# Actual switching character of every masked redraw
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

def rowDelta (x : O₀) (t : TrialSlots m l r) : ProfileChar p k :=
  Adaptive.projection ℓ (x (u t)).val / Adaptive.projection ℓ (observed p T hp hG a (u t))

variable (L : BaselineLabel E (ℓ.comp a.val.val)) (start : Prop) (flag : ℕ → PrimeSet → Prop)

theorem rowDelta_eq (x : O₀) :
    (rowData E p k ℓ T hp hG a u L).delta
      (rowStream E p k ℓ move T hp hG a u start flag) x =
    rowDelta E p k ℓ move T hp hG a u x := by
  funext t
  have hd : orderOf (observed p T hp hG a (u t)).2 ∣
      (observed p T hp hG a (u t)).1.val - 1 := divides_label p T hp hG a (u t)
  rw [rowDelta, Adaptive.projection_eq _ hd]
  rfl

include ready

theorem rowMark_origin :
    ((redrawEquiv E p k ℓ move T hp hG a ready)
      (rowOrigin E p k ℓ move T hp hG a)).val = a := by
  apply Subtype.ext
  apply Subtype.ext
  rw [row_redrawn, rowOrigin_build E p k ℓ move T hp hG a ready,redrawn_self,realize_marked]
  rfl

theorem row_character (x : O₀) (bits : TrialSlots m l r → Bool) :
    ℓ.comp (rowMark E p k ℓ move T hp hG a u ready x bits).val.val =
      ℓ.comp a.val.val * ∏ t, rowDelta E p k ℓ move T hp hG a u x t ^ (bits t).toNat := by
  have h := PatchingRow.expand T (m₀) (box₀) (rowOrigin E p k ℓ move T hp hG a)
    x ℓ hG u bits
  rw [rowOrigin_build E p k ℓ move T hp hG a ready,redrawn_self,realize_marked] at h
  rw [rowMark,row_redrawn]
  exact h

#print axioms rowMark_origin
#print axioms row_character

end Sites
end ECPoints.Exclusion.Pair
