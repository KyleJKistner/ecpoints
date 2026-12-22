import Bridge.CommonHistoryAdaptiveBandRows

/-!
# A failed thick row has a failed adaptive search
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

variable (bad : ∀ v, IsBadPrime E p v → v ∈ ({p} ∪ T : PrimeSet))
    (full : C.map ℓ = ⊤) (hr : 0 < r) (start : Prop) (flag : ℕ → PrimeSet → Prop)
local notation "L₀" => band_spare E p k ℓ move T hp hG C m l r a h bad full
local notation "D₀" => rowData E p k ℓ T hp hG a (u₀) (L₀)
local notation "H₀" => rowStream E p k ℓ move T hp hG a (u₀) start flag
local notation "pass₀" => bandPass E p k ℓ move T hp hG C hi d m l r a h
local notation "good₀" => bandGood E p k ℓ move T hp hG C hi d m l r

/-- After excluding thin intervals a failed row must be active and
some specific target search must have failed on this right tuple. -/
theorem band_failure (thick : Tame.Thin.all_occupied X (x₀)) (x : O₀)
    (fail : ¬ (good₀) (a,((e₀) x).val)) :
    ∃ hd : dimension ℓ (χ₀) a.val = d, ∃ w : Target d m,
      ¬ ((D₀).search (H₀) hr (originalBasis E hp ℓ hi a.val hd) hp w).found (w.order*l) r x := by
  by_contra hn
  apply fail
  refine (bandGood_redraw E p k ℓ move T hp hG C hi d m l r a h x).mpr ⟨thick,?_⟩
  intro hd
  have valid := bandValid E p k ℓ move T hp hG C m l r a h bad full
  have trials := (D₀).prime_trials (H₀) hr (originalBasis E hp ℓ hi a.val hd) hp valid
    (x := x) (fun w => Classical.byContradiction (fun h => hn ⟨hd,w,h⟩))
  rw [rowDelta_eq (m := m) (l := l) (r := r) E p k ℓ move T hp hG a (u₀) (L₀) start flag x] at trials
  exact trials

#print axioms band_failure

end Sites
end ECPoints.Exclusion.Pair
