import Bridge.CommonHistoryAdaptiveBandFailure
import Bridge.CommonHistoryAdaptiveExhaustion
import Bridge.PowerPairRows
import Bridge.PowerTrialBudget
import Bridge.PowerTrialFailure
import Bridge.PowerTrialIdeals

/-!
# All failed tests on a thick, populated row

The possible exceptional prefix is charged to the two completed conductors.
All per-target rates are used before removing interrupted histories.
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
local notation "R₀" => record E p k ℓ move T hp hG
local notation "room₀" => room E p k ℓ T hp hG C (N₀) X
local notation "χ₀" => family E p k hp ℓ

variable (a b : ↥(MarkedSpace G X))
    (h : room E p k ℓ T hp hG C ((m-1)*l*r) X a)
local notation "x₀" => reduced T (markedCoordinates p hp hG a)
local notation "O₀" => tuple E p k ℓ move T hp hG a
local notation "u₀" => used C ((R₀) a) (N₀) (And.right h move)
local notation "e₀" => redrawEquiv E p k ℓ move T hp hG a (And.left h)

variable (bad : ∀ v, IsBadPrime E p v → v ∈ ({p} ∪ T : PrimeSet))
    (full : C.map ℓ = ⊤) (hr : 0 < r)
local notation "L₀" => band_spare E p k ℓ move T hp hG C m l r a h bad full
local notation "D₀" => rowData E p k ℓ T hp hG a (u₀) (L₀)

variable {D g M : ℕ} (W : IdealLaw D) (hD : 2 ≤ D)
local notation "S₀" => (Union.union (Singleton.singleton p) T : PrimeSet)
local notation "F₀" => exceptionalPrefix p T a W hD
local notation "H₀" => rowStream E p k ℓ move T hp hG a (u₀) True (F₀)
local notation "good₀" => bandGood E p k ℓ move T hp hG C hi d m l r

def bandRisk (z : (A₀) × (A₀)) : Prop :=
  ∃ R : PrimeSet, (∀ v ∈ R, v.val ∣ kwConductor (ECPoints.Statement.fixedField z.2.val)) ∧
    ¬ clear (W.family (S₀) hD) Limits.threshold X (charge z.1 R)

local notation "risk₀" => bandRisk (X := X) (G := G) p T W hD

variable (active : ∀ i, move i)
  (size : Nat.card G ≤ p.val ^ g)
  (norm : Packet.IdealReady W ({p} ∪ T) hD g M (({p} ∪ T : PrimeSet).card) E p X)
  (cap : fieldCap p g M ≤ D)
  (dim : ∀ w : Target d m, recordCap p w.order l d ≤ M)
  (pos : 0 < M)

include h bad full hr active size norm cap dim pos

theorem band_stopped (thick : Tame.Thin.all_occupied X (x₀)) :
    prob (fun b : classOf (R₀) a => ¬(good₀) (a,b.val) ∧ ¬(risk₀) (a,b.val)) ≤
      trialLoss d m l M r := by
  refine le_trans (le_of_eq (uniform E p k ℓ move T hp hG a h.1
      (fun b => ¬(good₀) (a,b) ∧ ¬(risk₀) (a,b)))) ?_
  let P := fun x : O₀ => ¬(good₀) (a,((e₀) x).val) ∧ ¬(risk₀) (a,((e₀) x).val)
  change prob P ≤ trialLoss d m l M r
  have hit := band_failure E p k ℓ move T hp hG C hi d m l r a h bad full hr True (F₀) thick
  by_cases hd : dimension ℓ (χ₀) a.val = d
  · let b₀ := originalBasis E hp ℓ hi a.val hd
    let search := fun w : Target d m => (D₀).search (H₀) hr b₀ hp w
    let fail := fun w : Target d m => fun x : O₀ =>
      ¬ (search w).found (w.order*l) r x ∧ ¬ (search w).interrupted (w.order*l) r x
    refine Row.failures P fail
      (fun w => ((w.order*l:ℕ):ℝ) * (1 - 1/(2*(M:ℝ)))^r) ?_ ?_
    · intro x hx
      obtain ⟨_,w,hw⟩ := hit x hx.1
      refine ⟨w,hw,row_uninterrupted E p k ℓ move T hp hG a (u₀) (L₀)
        hr b₀ (F₀) w h.1 x ?_⟩
      exact fun R div _ no => hx.2 ⟨R,div,no⟩
    intro w
    have supply := row_of_law E p k ℓ move T hp hG a (u₀) (L₀) hr b₀ True w W hD
      h.1 thick (bandEligible E p k ℓ move T hp hG C m l r a h full active)
      bad size norm cap hi (dim w) (bandValid E p k ℓ move T hp hG C m l r a h bad full)
    exact row_exhaustion E p k ℓ move T hp hG a (u₀) (L₀) hr b₀ (F₀) w supply pos
  · have he : P = fun _ => False := funext fun x => propext
      ⟨fun hx => by obtain ⟨he,_⟩ := hit x hx.1; exact hd he,False.elim⟩
    rw [he]
    simpa [prob] using trialLoss_nonneg d m l M r pos

end Sites
end ECPoints.Exclusion.Pair

#print axioms ECPoints.Exclusion.Pair.Sites.band_stopped
