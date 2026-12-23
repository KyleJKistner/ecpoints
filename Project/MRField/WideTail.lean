import MRField.WideSupply
import MRField.ProfileSupply

/-! # Tail budget on a wide conditional product -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m n : ℕ} [hp : Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {E : Character k → Prop}

namespace Experiment
open Symbols Finset
open scoped BigOperators
open Ambient Orbit
variable {s' : Setup h (p^(m+1))} {c' : Atom (Arch.number k) (p^(m+1)) → A}
    (e : Experiment s' c' E x U a b i J ε) (hj : Sum.inr (j,none) ∈ e.T)
    {d l : ℕ} (hd : d < m+1) (V : SAV.AbVar k)
local notation "slots" => e.Retained (e.entry hj)
local notation "pairs" => e.Decorated (e.entry hj)
local notation "q₀" => p^(m+1)
open Uniform Function
variable (μ : Places k (p^(m+1))) (hn : 1 < p^(m+1)) (t : Bool × Candidates V p d l)
variable (δ : ℝ)
local notation "mark₀" => e.entry hj
local notation "flags" => e.staticSlot mark₀
local notation "C" => e.boundedCode hj V hd μ hn t
local notation "π₁" => reportCell C δ flags
variable (y : Uniform.Record (reportCell (e.boundedCode hj V hd μ hn t) δ (e.staticSlot (e.entry hj))))
local notation "fibres" => Uniform.Cell π₁ y
local notation "draw" => Uniform.forget π₁ y
variable (clean : ∀ v ∉ s'.S, Good V p v.resPrime)
    (z₀ : ∀ u, Uniform.Cell (reportCell (e.boundedCode hj V hd μ hn t) δ
      (e.staticSlot (e.entry hj))) y u)
local notation "R" => e.wide hj hd V μ hn t δ y clean z₀
local notation "scarce" => thinSlots C δ (draw z₀)
open MRChecks.Quotas

variable {ρ : ℝ} (P : Bounds)
variable [∀ u, Fintype (e.Decorated (e.entry hj) u)]

theorem wide_tail (hb : 0 < b) (hi : 4 ≤ b*i) (room : SpaceFor a b J (budgetSize t.2) P ρ)
    (small : ((scarce).card : ℝ) ≤ ρ*Fintype.card slots)
    (hl : Choices.Large (N := t.2) P) (r : ℕ) (hz : e.markedEvent hj V hd μ hn r t (draw z₀))
    (hs : (R).board.Strikes P) :
    prob (fun z : ∀ u, fibres u => e.markedEvent hj V hd μ hn r t (draw z)) *
      ((r:ℝ)+1) ≤ baseline V t.2 P := by
  let _ := Fintype.ofFinite (Block t.2)
  have hw : within t.2 ((R).θ (R).base) ((R).sites univ (R).base) := by
    rw [e.wide_all hj hd V μ hn t δ y clean z₀]
    exact hz.1
  have hr := (R).ready P hl (e.wide_supply hj hd V μ hn t δ y clean z₀ P hb hi room small) hw
  apply le_trans _ ((R).board.bound (budgetSize t.2) P hr hs r)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply prob_change
  intro z hz'
  change r ≤ rnk t.2 (full t.2) _ ((R).sites univ z)
  rw [e.wide_all hj hd V μ hn t δ y clean z₀]
  exact Nat.le_of_lt hz'.2

end Experiment
end Sampling
end MRField

#print axioms MRField.Sampling.Experiment.wide_tail
