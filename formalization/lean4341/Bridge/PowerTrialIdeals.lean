import Bridge.PowerTrialStep
import Bridge.PowerReplacementCommonMargin

/-!
# From a bounded-degree prime ideal law to the conditional row bound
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

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (B : PrimeSet) (move : ℕ → Prop)

variable (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (a b : ↥(MarkedSpace G X))
local notation "m₀" => markedCoordinates p hp hG a
local notation "m₁" => markedCoordinates p hp hG b
local notation "x₀" => reduced T (m₀)
local notation "x₁" => reduced T (m₁)
local notation "B₀" => retained E p (x₀)

local notation "C₀" => code E p k ℓ (B₀) move
local notation "L₀" => label (C₀) X (x₀)

open PairSchedule PairSchedule.Adaptive ECPoints.PowerLocal.Replacement
open ECPoints.Global.RelativeVariety.Residues
open scoped ECPoints.Tate
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000
variable {m l r d : ℕ}
    (u : TrialSlots m l r ↪ ↥(occupied X (reduced T (markedCoordinates p hp hG a))))
    (L : BaselineLabel E (ℓ.comp a.val.val))
    (hr : 0 < r)
    (b₀ : Module.Basis (Fin d) (ZMod p)
      (Higher.tupleSel E p k (decode p k (ℓ.comp a.val.val))))
    (start : Prop) (flag : ℕ → PrimeSet → Prop) (w : Target d m)

local notation "S₀" => (Union.union (Singleton.singleton p) T : PrimeSet)
local notation "O₀" => tuple E p k ℓ move T hp hG a
local notation "D₀" => rowData E p k ℓ T hp hG a u L
local notation "H₀" => rowStream E p k ℓ move T hp hG a u start flag
local notation "opts₀" => options E p k ℓ move T hp hG a

variable {D g d₀ : ℕ} (W : IdealLaw D) (hD : 2 ≤ D)

def exceptionalPrefix (_ : ℕ) (R : PrimeSet) : Prop :=
  ¬ clear (W.family (S₀) hD) Limits.threshold X (charge a R)

local notation "flag₀" => exceptionalPrefix p T a W hD

def eligibleRow : Prop :=
  ∀ t, move (u t).val ∧ MarkedData.width E p (occupant X (x₀) (u t)) = 0 ∧
    (Subgroup.zpowers (Split.value (x₀) (occupant X (x₀) (u t)))).map ℓ = ⊤

variable (ready : BoxReady X (reduced T (markedCoordinates p hp hG a)))
  (thick : Tame.Thin.all_occupied X (reduced T (markedCoordinates p hp hG a)))
  (slots : eligibleRow E p k ℓ move T hp hG a u)
  (bad : ∀ v, IsBadPrime E p v → v ∈ ({p} ∪ T : PrimeSet))
  (size : Nat.card G ≤ p.val ^ g)
  (norm : Packet.IdealReady W ({p} ∪ T) hD g d₀ (({p} ∪ T : PrimeSet).card) E p X)
  (cap : fieldCap p g d₀ ≤ D)
  (hi : (ECPoints.Curve.residual E p).IsIrreducible)
  (dim : recordCap p w.order l d ≤ d₀)

include ready thick slots bad size norm cap hi dim

theorem available_of_law : available E p k ℓ move T hp hG a u L b₀ (flag₀) w d₀ := by
  intro q j U R η hU wit ok
  let t := spot w q j
  obtain ⟨active,silent,full⟩ := slots t
  have safe : clear (W.family (S₀) hD) Limits.threshold X (charge a R) :=
    Classical.byContradiction ok
  have h := ideal_success_margin E p k ℓ move T hp hG a ready (u t) q trialOrder U R η b₀
    (w.matrix p) active silent full size bad hU norm safe cap thick hi wit
    (w.shape p) le_rfl dim
  exact offer E p k ℓ move T hp hG a (u t) q trialOrder U R η b₀ (w.matrix p) h

theorem row_of_law (valid : (D₀).Valid) :
    Row.offers ((D₀).search
      (rowStream E p k ℓ move T hp hG a u start (flag₀)) hr b₀ hp w) (w.order*l) r d₀ :=
  row_offers E p k ℓ move T hp hG a u L hr b₀ start (flag₀) w d₀ valid
    (available_of_law E p k ℓ move T hp hG a u L b₀ w W hD
      ready thick slots bad size norm cap hi dim)

end Sites
end ECPoints.Exclusion.Pair

#print axioms ECPoints.Exclusion.Pair.Sites.available_of_law
#print axioms ECPoints.Exclusion.Pair.Sites.row_of_law
