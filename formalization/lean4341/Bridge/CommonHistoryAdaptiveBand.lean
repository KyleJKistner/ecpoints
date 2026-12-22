import Bridge.CommonHistoryAdaptiveRows
import Bridge.ProcyclicTiltBandsAll
import Bridge.PowerThinMarked

/-!
# Good histories on the actual pair of marked characters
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

open ECPoints.Curve ECPoints.Global.RelativeVariety
open Selmer
open scoped Fin.CommRing
set_option synthInstance.maxHeartbeats 420000

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (move : ℕ → Prop)
    (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (C : Subgroup G) (hi : (ECPoints.Curve.residual E p).IsIrreducible)
    (d m l r : ℕ)
local notation "N₀" => ((m-1)*l*r)
local notation "A₀" => Subtype (fun φ => φ ∈ MarkedSpace G X)
local notation "R₀" => record E p k ℓ move T hp hG
local notation "room₀" => room E p k ℓ T hp hG C (N₀) X
local notation "χ₀" => family E p k hp ℓ

variable (a b : ↥(MarkedSpace G X))
    (h : room E p k ℓ T hp hG C ((m-1)*l*r) X a)
local notation "x₀" => reduced T (markedCoordinates p hp hG a)
local notation "O₀" => tuple E p k ℓ move T hp hG a
local notation "u₀" => used C ((R₀) a) (N₀) (And.right h move)
local notation "e₀" => redrawEquiv E p k ℓ move T hp hG a (And.left h)

/-- The concrete criterion on one right-hand tuple. It is vacuous for
every dimension other than the one being tested. -/
def bandPass (x : O₀) : Prop :=
  ∀ hd : dimension ℓ (χ₀) a.val = d,
    PrimeTrials (rowDelta E p k ℓ move T hp hG a (u₀) x) hp
      (originalBasis E hp ℓ hi a.val hd) m l

/-- The surviving histories for the masked draw. Demand just one
successful row in the coordinates pulled back from the actual pair. -/
def bandGood (z : (A₀) × (A₀)) : Prop :=
  ∃ hr : (room₀) z.1,
    Tame.Thin.all_occupied X (reduced T (markedCoordinates p hp hG z.1)) ∧
    ∃ he : (R₀) z.2 = (R₀) z.1,
      bandPass E p k ℓ move T hp hG C hi d m l r z.1 hr
        ((redrawEquiv E p k ℓ move T hp hG z.1 hr.1).symm ⟨z.2,he⟩)

local notation "pass₀" => bandPass E p k ℓ move T hp hG C hi d m l r a h
local notation "good₀" => bandGood E p k ℓ move T hp hG C hi d m l r

theorem bandGood_redraw (x : O₀) :
    (good₀) (a,((e₀) x).val) ↔ Tame.Thin.all_occupied X (x₀) ∧ (pass₀) x := by
  constructor
  · rintro ⟨_,thick,_,passes⟩
    change (pass₀) ((e₀).symm ((e₀) x)) at passes
    exact ⟨thick, (congrArg (pass₀) ((e₀).symm_apply_apply x)).mp passes⟩
  · rintro ⟨thick,passes⟩
    refine ⟨h,thick,((e₀) x).property,?_⟩
    change (pass₀) ((e₀).symm ((e₀) x))
    rwa [Equiv.symm_apply_apply]

#print axioms bandGood_redraw

end Sites
end ECPoints.Exclusion.Pair
