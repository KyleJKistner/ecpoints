import Bridge.PowerReplacementPositions

/-!
# The exposed coordinate test suffices for the whole experiment

The swap at position i preserves the old history. This turns a test
on the finite mark law at just that position into the full test on
the conditional history even when the mark spaces are different.
The exceptional event is the occurrence of a failing test.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 110000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (d : ℕ)
local notation "M" => p.val ^ (d+1)
local notation "C" => Multiplicative (ZMod (M))
local notation "k" => ZMod p
variable (m : ℕ)
variable {Ω Γ : Type} [Fintype Ω]

open Positions
namespace Intervals
variable {E p d m} {X : Fin m → Type} [∀ i, Fintype (X i)] (B : Intervals E p d m X)

theorem stable (i : Fin m) (y : Row X) :
    ∀ z ∈ B.model.fibre i y, ∀ a, (exchange X i).reset z a ∈ B.model.fibre i y := by
  simp only [Experiment.fibre,Finset.mem_filter,Finset.mem_univ,true_and]
  intro z hz a
  exact (unchanged z i a).trans hz

theorem frequency (i : Fin m) (y : Row X) (h : B.test i y) : B.model.Frequency i y := by
  intro x hx ne
  let P (a : X i) := restrictAt E p (B.prime i a) x = 0
  have aux := (exchange X i).bound (B.model.fibre i y) B.model.μ (B.w i) B.model.nonneg
    (B.pos i) (B.stable i y) (fun z _ a => balance B.w z i a) P
    (Experiment.tolerance p) (h x hx ne)
  apply le_trans _ aux
  apply Finset.sum_le_sum
  intro z _
  change (if restrictAt E p ((B.draw z).place i) x = 0 then B.model.μ z else 0) ≤
    (if P (z i) then B.model.μ z else 0)
  rw [B.location]

theorem checked : B.model.Checked :=
  B.model.check B.model_known B.survived fun i y h => B.frequency i y (h i (Nat.lt_succ_self _))

variable (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) {t : ℕ} {u δ : ℚ}

def block (B : Intervals E p d m X) (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    {t : ℕ} (total : ∀ y, (B.draw y).A.hits.card ≤ t)
    (budget : (2:ℚ) ^ allowance (c₃ E p) t m ≤ 3^m) : WideBlock E p d :=
  B.checked.counted odd hi total budget

def failed (y : Row X) := ∃ i : Fin m, ¬B.test i y

theorem lost : B.model.lost = Selmer.Support.mass (weight B.w) B.failed := by
  have eq : (fun y => ¬B.model.alive m y) = B.failed := by
    funext y
    change (¬∀ i : Fin m, i.val < m → B.test i y) = (∃ i : Fin m, ¬B.test i y)
    simp only [Fin.isLt,true_implies,not_forall]
  rw [Experiment.lost,eq]
  rfl

include odd hi in
theorem upper (total : ∀ y, (B.draw y).A.hits.card ≤ t)
    (window : Window u δ (c₃ E p) t m) (small : 1580*δ ≤ 337*u) (n : ℕ) :
    B.model.upper n ≤ Selmer.Support.mass (weight B.w) B.failed +
      (13/2) * B.model.weight / 2^n := by
  rw [← B.lost]
  exact B.checked.tail_of_counts odd hi total window small n

end Intervals
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Intervals.frequency
#print axioms ECPoints.PowerLocal.Replacement.Intervals.block
#print axioms ECPoints.PowerLocal.Replacement.Intervals.upper
