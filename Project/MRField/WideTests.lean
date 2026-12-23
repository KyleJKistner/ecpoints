import MRField.WideTail
import MRField.PricedEvent
import MRField.RareLimit

/-! # A bound for all one-place tests on large cells suffices -/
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

def widePass (clean : ∀ v ∉ s'.S, Good V p v.resPrime) (P : Bounds) :=
  let _ : ∀ u, Fintype (pairs u) := e.enumerate hj
  ∀ (y : Uniform.Record π₁) (z₀ : ∀ u, Uniform.Cell π₁ y u),
    (e.wide hj hd V μ hn t δ y clean z₀).board.Strikes P

theorem no_charged (P : Bounds) {ρ η : ℝ} (hb : 0 < b) (hi : 4 ≤ b*i)
    (hr : 0 < ρ) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hc : Nat.card (Code V t.2) * δ ≤ ρ*η)
    (room : SpaceFor a b J (budgetSize t.2) P ρ) (hl : Choices.Large (N := t.2) P)
    (r : ℕ) (hs : e.widePass hj hd V μ hn t δ clean P) :
    ¬ e.charged hj V hd μ hn r P η t := by
  let _ : ∀ u, Fintype (pairs u) := e.enumerate hj
  let _ : ∀ u, Nonempty (pairs u) := e.pair_exists hj
  let _ := Fintype.ofFinite (Block t.2)
  have hf : Finite (Code V t.2) := inferInstance
  refine Uniform.bounded_products C δ (P := e.markedEvent hj V hd μ hn r t)
    hr hη hδ hc flags (baseline_nonneg V t.2 P) r ?_
  intro y' z draw' hz hsmall
  apply le_trans _ (e.wide_tail hj hd V μ hn t δ y' clean z P hb hi room hsmall hl r hz (hs y' z))
  exact mul_le_mul_of_nonneg_right (prob_change (fun _ h => h)) (by positivity)

end Experiment
end Sampling
end MRField

#print axioms MRField.Sampling.Experiment.no_charged
