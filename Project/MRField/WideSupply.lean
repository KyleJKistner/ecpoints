import MRField.WideChoices
import MRField.RareQuota

/-! # The cost of fixing rare records and of losing their split credits -/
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

theorem wide_fixed :
    ((R).fixed.card : ℝ) ≤ ((univ.filter flags).card : ℝ) + (scarce).card := by
  have h : (R).fixed ⊆ univ.filter flags ∪ scarce := by
    intro u hu
    have hu' : pinned C δ flags u (draw z₀ u) := (mem_filter.mp hu).2.1
    apply mem_union.mpr
    exact hu'.imp (fun h => mem_filter.mpr ⟨mem_univ _,h⟩)
      (fun h => mem_filter.mpr ⟨mem_univ _,h⟩)
  exact_mod_cast (card_le_card h).trans (card_union_le _ _)

theorem wide_split :
    (∑ u, credit (e.mainSlot mark₀ u)) ≤ (∑ u, credit ((R).split u)) + (scarce).card := by
  have h : ((scarce).card : ℝ) = ∑ u, if scarceCell (C u) δ (draw z₀ u) then (1:ℝ) else 0 := by
    rw [sum_boole]; rfl
  rw [h,← sum_add_distrib]
  apply sum_le_sum
  intro u _
  change credit _ ≤ credit (if scarceCell (C u) δ (draw z₀ u) then false else e.mainSlot mark₀ u) + _
  split
  · unfold credit
    split <;> norm_num
  simp

variable {ρ : ℝ} (P : Bounds)

theorem wide_supply (hb : 0 < b) (hi : 4 ≤ b*i) (room : SpaceFor a b J (budgetSize t.2) P ρ)
    (small : ((scarce).card : ℝ) ≤ ρ*Fintype.card slots) :
    (R).Supply P := by
  have h := e.retained_lower mark₀
  have hmore : (0:ℝ) < Fintype.card slots := by linarith
  refine ⟨Nat.cast_pos.mp hmore,room.sparse hb hi hmore.le ?_ h
      (e.wide_fixed hj hd V μ hn t δ y clean z₀) small,
    room.plenty hi hmore.le (e.retained_size mark₀) (e.retained_supply mark₀)
      (e.wide_split hj hd V μ hn t δ y clean z₀) small⟩
  exact e.static_size mark₀ _ fun _ hu => (mem_filter.mp hu).2

end Experiment
end Sampling
end MRField

#print axioms MRField.Sampling.Experiment.wide_supply
