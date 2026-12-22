import Bridge.CommonHistoryAdaptiveProfile

/-!
# A genuine masked marked redraw supplies the prepared-history witness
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

open ECPoints.Curve ECPoints.Global.RelativeVariety
open ECPoints.Conductor.Primitive
open scoped Fin.CommRing
variable (ready : BoxReady X (reduced T (markedCoordinates p hp hG a)))

variable (bad : ∀ v, IsBadPrime E p v → v ∈ ({p} ∪ T : PrimeSet))
local notation "Δ₀" => rowDelta E p k ℓ move T hp hG a u
local notation "M₀" => rowMark E p k ℓ move T hp hG a u ready
variable (hi : (ECPoints.Curve.residual E p).IsIrreducible)

open Selmer
variable {d : ℕ}
include ready bad hi

/-- A successful row supplies a single profile and a single code table, shared
by all targets. The entries present the actual masked marked characters. -/
theorem row_prepared (x : O₀)
    (hd : dimension ℓ (family E p k hp ℓ) a.val = d)
    (trials : PrimeTrials ((Δ₀) x) hp (originalBasis E hp ℓ hi a.val hd) m l) :
    ∃ (seen : LocalProfile E p k)
      (code : (TrialSlots m l r → Bool) → SkewHermMod p k d m),
      (∀ b, profileOf E p k (ℓ.comp ((M₀) x b).val.val) = seen) ∧
      (∀ b, Presents ℓ (family E p k hp ℓ) (quotientCodes p k d m)
        ((M₀) x b).val (code b)) ∧
      ∀ t : Target d m, RealizesShape t.below l code (t.matrix p) := by
  obtain ⟨W⟩ := row_framed E p k ℓ move T hp hG a u ready bad hi x hd
  exact ⟨_, W.code m, row_profile E p k ℓ move T hp hG a u ready bad x,
    W.code_presents m, W.shapes trials⟩

variable (L : BaselineLabel E (ℓ.comp a.val.val)) (start : Prop) (flag : ℕ → PrimeSet → Prop)
local notation "D₀" => rowData E p k ℓ T hp hG a u L
local notation "H₀" => rowStream E p k ℓ move T hp hG a u start flag

/-- The greedy per-target searches suffice. The observation record is the
strict prefix, with no information about unused future positions. -/
theorem row_found (x : O₀)
    (hd : dimension ℓ (family E p k hp ℓ) a.val = d)
    (hr : 0 < r) (valid : (D₀).Valid)
    (found : ∀ w : Target d m, ((D₀).search (H₀) hr
      (originalBasis E hp ℓ hi a.val hd) hp w).found (w.order*l) r x) :
    ∃ (seen : LocalProfile E p k)
      (code : (TrialSlots m l r → Bool) → SkewHermMod p k d m),
      (∀ b, profileOf E p k (ℓ.comp ((M₀) x b).val.val) = seen) ∧
      (∀ b, Presents ℓ (family E p k hp ℓ) (quotientCodes p k d m)
        ((M₀) x b).val (code b)) ∧
      ∀ t : Target d m, RealizesShape t.below l code (t.matrix p) := by
  have trials := (D₀).prime_trials (H₀) hr (originalBasis E hp ℓ hi a.val hd) hp valid found
  rw [rowDelta_eq] at trials
  exact row_prepared E p k ℓ move T hp hG a u ready bad hi x hd trials

#print axioms row_prepared
#print axioms row_found

end Sites
end ECPoints.Exclusion.Pair
