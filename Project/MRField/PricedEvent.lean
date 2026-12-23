import MRField.EscapingTest

/-! # Pigeonhole for a uniform rank budget with an additional error per test -/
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
open Uniform MRChecks.Quotas

def charged (V : SAV.AbVar k) (hd : d < m+1) (μ : Places k q₀)
    (hn : 1 < q₀) (r : ℕ) (P : Bounds) (η : ℝ) (t : Bool × Candidates V p d l) :=
  Uniform.Dense (baseline V t.2 P / ((r:ℝ)+1) + η) (e.markedEvent hj V hd μ hn r t)

def costCount (V : SAV.AbVar k) (p d l : ℕ) [Fact p.Prime] := Nat.card (Bool × Candidates V p d l)

theorem select_charged (μ : Places k q₀) (hn : 1 < q₀) (P : Bounds) (r : ℕ)
    {η ξ : ℝ} (he : 0 ≤ ξ) (h : Uniform.Dense ξ (e.excess hj V hd μ hn l r))
    (hc : totalCost V p d l P ≤ (ξ - costCount V p d l * η) * ((r:ℝ)+1)) :
    ∃ t : Bool × Candidates V p d l, e.charged hj V hd μ hn r P η t := by
  let _ := Fintype.ofFinite (Bool × Candidates V p d l)
  let _ : ∀ u, Fintype (pairs u) := e.enumerate hj
  let _ : ∀ u, Nonempty (pairs u) := e.pair_exists hj
  let F := e.markedEvent hj V hd μ hn (l := l) r
  have hf : ∀ z, e.excess hj V hd μ hn l r z → ∃ t, F t z := by
    rintro z ⟨b,N,hw,hr⟩
    exact ⟨⟨b,N⟩,hw,hr⟩
  have hr : 0 < (r:ℝ)+1 := by positivity
  have hs : (∑ t : Bool × Candidates V p d l, (baseline V t.2 P + η*((r:ℝ)+1))) ≤
      ξ*((r:ℝ)+1) := by
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
    change totalCost V p d l P + (costCount V p d l : ℝ) * (η*((r:ℝ)+1)) ≤ _
    linarith
  obtain ⟨t,ht⟩ := one_test F (h.prob_lt he) hf (r := r)
    (fun t => baseline V t.2 P + η*((r:ℝ)+1)) hs
  refine ⟨t,?_⟩
  have ht' : baseline V t.2 P / ((r:ℝ)+1) + η < prob (F t) := by
    apply (mul_lt_mul_iff_left₀ hr).mp
    rw [add_mul,div_mul_cancel₀ _ hr.ne']
    exact ht
  rw [Uniform.uniform,lt_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at ht'
  unfold charged Uniform.Dense
  rw [Nat.card_eq_fintype_card (α := ∀ u, pairs u)]
  exact ht'

end Experiment
end Sampling
end MRField

#print axioms MRField.Sampling.Experiment.select_charged
