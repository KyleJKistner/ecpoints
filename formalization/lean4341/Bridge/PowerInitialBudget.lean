import Bridge.PowerRankBudget
import Bridge.PowerInitialCounts

/-!
# The initial rank cut for the actual primitive residual groups

The count of unselected effective width-one places suffices in the
observable test. The frequency criterion proves it often applies once
the three effective counts and nominal mass are in the stated windows.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 205000
namespace ECPoints.PowerLocal
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open ECPoints.Global.NorthBridge
open ECPoints.Local.Points
open Selmer Primitive ContinuousFibre ArithDual.Audit ResidualRows
open scoped Matrix Topology ECPoints.Tate Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
open Module ECPoints.PrimePowerSwitch
open scoped Classical
variable (d : ℕ) (K : Coef.Model p.val (p.val^(d+1)))
  (α : North.GQ →* Multiplicative (ZMod (p.val^(d+1))))

local notation "W" => localSpace E p q d α
local notation "U" => Curve.unramifiedAt E p q
local notation "k" => ZMod p
local notation "A" => Higher.tupleSel E p d (decoded p d α)

open MarkedData
local notation "C" => Multiplicative (ZMod (p.val^(d+1)))
variable (lcα : IsLocallyConstant α) (odd : 3 ≤ p.val)
open Filter
variable (T : Set Nat.Primes)
local notation "r" => Curve.restrictAt E p q
local notation "X" => stage E p d α T
local notation "Y" => stage E p d α (insert q T)
local notation "F" => retainedEffective E p d α
open ECPoints.Drift
local notation "n₁" => widthCount E p d α lcα odd 1
local notation "n₂" => widthCount E p d α lcα odd 2
local notation "m₁" => maskedCount E p d α lcα odd T 1
local notation "h₀" => finrank (k) (X)
local notation "c₀" => c₃ E p

theorem masked_le (j : ℕ) :
    maskedCount E p d α lcα odd T j ≤ widthCount E p d α lcα odd j := by
  apply Finset.card_le_card
  intro v hv
  obtain ⟨ha,_,he⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨ha,he⟩

variable {u δ L : ℚ}

theorem initial_observed
    (f : Forecast u δ (c₀) (n₁) (n₂) (m₁) L) :
    Observed u δ (c₀) ((n₁) - (m₁)) (n₂) L :=
  f.observed (masked_le E p d α lcα odd T 1)

theorem initial_cut
    (f : Forecast u δ (c₀) (n₁) (n₂) (m₁) L) (slack : 135 * δ ≤ 2 * u) :
    5 * ((h₀) : ℚ) ≤ 2 * L :=
  (initial_observed E p d α lcα odd T f).two_fifths
    (initial_bound E p d α lcα odd T) slack

theorem initial_budget
    (f : Forecast u δ (c₀) (n₁) (n₂) (m₁) L) (slack : 2720 * δ ≤ 59 * u) :
    100 * ((h₀) : ℚ) ≤ 44 * L :=
  (initial_observed E p d α lcα odd T f).budget
    (initial_bound E p d α lcα odd T) slack

theorem initial_cut_of_counts (pos : 0 ≤ u) (fixed : ((c₀) : ℚ) ≤ u / 81)
    (first : |((n₁) : ℚ) - u| ≤ u / 81)
    (second : |((n₂) : ℚ) - u / ((p.val : ℚ)^2 - 1)| ≤ u / 81)
    (selected : |((m₁) : ℚ) - 19 * u / 20| ≤ u / 81)
    (nominal : |L - 19 * u / 20| ≤ u / 81) :
    5 * ((h₀) : ℚ) ≤ 2 * L := by
  apply initial_cut E p d α lcα odd T
    (Forecast.of_frequencies p.val odd pos fixed first second selected nominal)
  linarith only [pos]


theorem initial_screened {Ω : Type*} {S : Finset Ω} {r₁ : Ω → ℕ}
    {good : Ω → Prop} {t : List ℚ}
    (f : Observed u δ (c₀) ((n₁) - (m₁)) (n₂) t.sum) (slack : 2720 * δ ≤ 59 * u)
    (valid : Selmer.Drift.Valid t)
    (law : Exposure r₁ good (t.map Drift.lower) (h₀) S) : Screened r₁ good S :=
  f.screened (initial_bound E p d α lcα odd T) slack valid law

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.initial_cut
#print axioms ECPoints.PowerLocal.initial_budget
#print axioms ECPoints.PowerLocal.initial_cut_of_counts
#print axioms ECPoints.PowerLocal.initial_screened
