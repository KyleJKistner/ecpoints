import Bridge.PowerTrialStopped
import Bridge.ProcyclicTiltBandsPrepared
import Bridge.ProcyclicTiltBandsRare
import Bridge.PowerReplacementCommonPrefix

/-!
# A single averaged error on the complete marked space
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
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

open PairSchedule PairSchedule.Adaptive ECPoints.PowerLocal.Replacement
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
local notation "R₀" => record (X := X) E p k ℓ move T hp hG
local notation "room₀" => room E p k ℓ T hp hG C (N₀) X
local notation "χ₀" => family E p k hp ℓ



variable {D g M : ℕ} (W : IdealLaw D) (hD : 2 ≤ D)

def supplied (a : A₀) : Prop :=
  (room₀) a ∧ Tame.Thin.all_occupied X (reduced T (markedCoordinates p hp hG a))

local notation "base₀" => supplied (X := X) E p k ℓ T hp hG C m l r
local notation "good₀" => bandGood (X := X) E p k ℓ move T hp hG C hi d m l r
local notation "risk₀" => bandRisk (X := X) (G := G) p T W hD
variable (bad : ∀ v, IsBadPrime E p v → v ∈ ({p} ∪ T : PrimeSet))
  (full : C.map ℓ = ⊤) (hr : 0 < r) (active : ∀ i, move i)
  (size : Nat.card G ≤ p.val ^ g) (cap : fieldCap p g M ≤ D)
  (dim : ∀ w : Target d m, recordCap p w.order l d ≤ M)
  (pos : 0 < M)
include bad full hr active size cap dim pos hi

theorem averaged [Fintype ↥(MarkedSpace G X)]
    (norm : Packet.IdealReady W ({p} ∪ T) hD g M (({p} ∪ T : PrimeSet).card) E p X)
    {err : ℝ} (risk : ∑ z ∈ Finset.univ.filter (risk₀), redraw (R₀) z ≤ err) :
    PreparedAt E p hp k ℓ d m l M r X (prob (fun a => ¬ (base₀) a) + err) := by
  apply band_preparedAt E p k ℓ move T hp hG C hi d m l M r bad
  have bound := over_rows (R₀) (base₀) (risk₀) (fun z => ¬ (good₀) z)
    (trialLoss_nonneg d m l M r pos)
    (fun a ha => band_stopped E p k ℓ move T hp hG C hi d m l r a ha.1 bad full hr W hD
      active size norm cap dim pos ha.2)
  refine le_trans (le_of_eq ?_) (bound.trans (add_le_add (add_le_add le_rfl risk) le_rfl))
  exact Finset.sum_congr (by ext z; simp only [Finset.mem_filter]) (fun _ _ => rfl)

end Sites
end ECPoints.Exclusion.Pair

#print axioms ECPoints.Exclusion.Pair.Sites.averaged
