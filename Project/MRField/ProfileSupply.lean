import MRField.ProfileBoard
import MRField.QuotaRoom

/-! # Enough split directions and a negligible number of fixed primes -/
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
local notation "π₀" => e.profile hj V hd μ hn t
variable (y : Uniform.Record (e.profile hj V hd μ hn t))
local notation "fibres" => Uniform.Cell π₀ y
local notation "draw" => Uniform.forget π₀ y
variable (clean : ∀ v ∉ s'.S, Good V p v.resPrime) (z₀ : ∀ u, Uniform.Cell (e.profile hj V hd μ hn t) y u)
local notation "mark₀" => e.entry hj
open MRChecks.Quotas
variable (P : Bounds)
local notation "R" => e.layout hj hd V μ hn t y clean z₀

theorem layout_supply (hb : 0 < b) (hi : 4 ≤ b*i) (room : Room a b J (budgetSize t.2) P) :
    (R).Supply P := by
  have h := e.retained_lower mark₀
  refine ⟨?_,room.sparse hb hi (e.layout_fixed hj hd V μ hn t y clean z₀) h,
    room.plenty hi (e.retained_size mark₀) (e.retained_supply mark₀)⟩
  have hn : (0:ℝ) < Fintype.card slots := by linarith
  exact Nat.cast_pos.mp hn

variable [∀ u, Fintype (e.Decorated (e.entry hj) u)]

theorem prob_change {Ω : Type} {f g : Fintype Ω} {P Q : Ω → Prop} (h : ∀ z, P z → Q z) :
    @prob Ω f P ≤ @prob Ω g Q := by
  cases Subsingleton.elim f g
  exact prob_mono h

theorem layout_tail (hb : 0 < b) (hi : 4 ≤ b*i) (room : Room a b J (budgetSize t.2) P)
    (hl : Choices.Large (N := t.2) P) (r : ℕ) (hz : e.markedEvent hj V hd μ hn r t (draw z₀))
    (hs : (R).board.Strikes P) :
    prob (fun z : ∀ u, fibres u => e.markedEvent hj V hd μ hn r t (draw z)) *
      ((r:ℝ)+1) ≤ baseline V t.2 P := by
  let _ := Fintype.ofFinite (Block t.2)
  have hw : within t.2 ((R).θ (R).base) ((R).sites univ (R).base) := by
    rw [e.layout_all hj hd V μ hn t y clean z₀]
    exact hz.1
  have hr := (R).ready P hl (e.layout_supply hj hd V μ hn t y clean z₀ P hb hi room) hw
  apply le_trans _ ((R).board.bound (budgetSize t.2) P hr hs r)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply prob_change
  intro z hz'
  change r ≤ rnk t.2 (full t.2) _ ((R).sites univ z)
  rw [e.layout_all hj hd V μ hn t y clean z₀]
  exact Nat.le_of_lt hz'.2

end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.layout_tail
