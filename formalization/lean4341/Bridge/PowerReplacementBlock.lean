import Bridge.PowerReplacementCells
import Bridge.PowerReplacementSlack

/-!
# Assigned-label experiments as actual finite width-two blocks

The fields of a WideBlock are constructed on the original outcomes.
Heights are the dimensions of assigned-label Selmer spaces. The
terminal comparison uses the complete assigned space even on paths
that fail a screening test.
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

namespace Experiment
variable {E p d m} (P : Experiment E p d m Ω Γ)
variable (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)

def rank (ω : Ω) := finrank (k) ((P.draw ω).A.space ∅)

def weight := ∑ ω, P.μ ω

def lost := Selmer.Support.mass P.μ (fun ω => ¬ P.alive m ω)

def upper (n : ℕ) := Selmer.Support.mass P.μ (fun ω => n ≤ P.rank ω)

omit [Fintype Ω] in
include odd hi in
theorem start {t : ℕ} (total : ∀ ω, (P.draw ω).A.hits.card ≤ t) :
    ∀ ω, P.level 0 ω ≤ allowance (c₃ E p) t m :=
  fun ω => (P.draw ω).start_le odd hi (total ω)

omit [Fintype Ω] in
include odd hi in
theorem paper {t : ℕ} {u δ : ℚ}
    (total : ∀ ω, (P.draw ω).A.hits.card ≤ t)
    (w : Window u δ (c₃ E p) t m) (small : 44 * δ ≤ 3 * u) :
    ∀ ω, 2 * P.level 0 ω ≤ m :=
  fun ω => (Nat.mul_le_mul_left _ (P.start odd hi total ω)).trans (w.paper_cut small)

namespace Checked
variable {P} (L : P.Checked)

def block (L : P.Checked) (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (h : ℕ) (start : ∀ ω, P.level 0 ω ≤ h) (budget : (2:ℚ)^h ≤ 3^m) :
    WideBlock E p d where
  Ω := Ω
  H := P.states
  states := P.finiteStates
  μ := P.μ
  pos := P.nonneg
  height := P.level
  alive := P.alive
  history := P.history
  m := m
  start := h
  initial := start
  sufficient := budget
  law := by
    intro i hi₁ y
    have h₁ := L.law odd hi i hi₁ y
    dsimp only at h₁ ⊢
    rw [Finset.filter_congr_decidable Finset.univ (fun ω => P.history i ω = y) _]
    exact h₁

def counted (L : P.Checked) (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    {t : ℕ} (total : ∀ ω, (P.draw ω).A.hits.card ≤ t)
    (budget : (2:ℚ) ^ allowance (c₃ E p) t m ≤ 3^m) : WideBlock E p d :=
  L.block odd hi _ (P.start odd hi total) budget

def from_window (L : P.Checked) (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    {t : ℕ} {u δ : ℚ} (total : ∀ ω, (P.draw ω).A.hits.card ≤ t)
    (w : Window u δ (c₃ E p) t m) (small : 1580 * δ ≤ 337 * u) : WideBlock E p d :=
  L.counted odd hi total (w.budget small)

include L odd hi in
theorem tail (h : ℕ) (start : ∀ ω, P.level 0 ω ≤ h) (budget : (2:ℚ)^h ≤ 3^m) (n : ℕ) :
    P.upper n ≤ P.lost + (13/2) * P.weight / 2^n := by
  have e : P.level m = P.rank := funext P.terminal
  have h₀ := WideBlock.bound odd (L.block odd hi h start budget) n
  change Selmer.Support.mass P.μ (fun ω => n ≤ P.level m ω) ≤ P.lost + (13/2) * P.weight / 2^n at h₀
  rw [e] at h₀
  exact h₀

include L odd hi in
theorem tail_of_counts {t : ℕ} {u δ : ℚ} (total : ∀ ω, (P.draw ω).A.hits.card ≤ t)
    (w : Window u δ (c₃ E p) t m) (small : 1580 * δ ≤ 337 * u) (n : ℕ) :
    P.upper n ≤ P.lost + (13/2) * P.weight / 2^n :=
  L.tail odd hi _ (P.start odd hi total) (w.budget small) n

end Checked
end Experiment
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Experiment.Checked.block
#print axioms ECPoints.PowerLocal.Replacement.Experiment.Checked.from_window
#print axioms ECPoints.PowerLocal.Replacement.Experiment.Checked.tail_of_counts
