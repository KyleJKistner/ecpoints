import MRField.HighProduct
import MRField.BoardBound
import MRField.GainBound
import MRField.SingleFibre

/-! # A single lattice and sign with more mass than the uniform tail bound -/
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

def baseline (N : Candidates V p d l) (P : Bounds) :=
  let _ := Fintype.ofFinite (Block N)
  cap (Block N) (budgetSize N) P

theorem baseline_nonneg (N : Candidates V p d l) (P : Bounds) :
    0 ≤ baseline V N P := MRChecks.Tight.positive _

def markedEvent (V : SAV.AbVar k) (hd : d < m+1) (μ : Places k q₀)
    (hn : 1 < q₀) (r : ℕ) (t : Bool × Candidates V p d l) (z : ∀ u, pairs u) :=
  let θ := signed (e.localModel hj hd hn z) t.1
  let S := e.positions hj V d μ z univ
  within t.2 θ S ∧ r < rnk t.2 (full t.2) θ S

def overBudget (V : SAV.AbVar k) (hd : d < m+1) (μ : Places k q₀)
    (hn : 1 < q₀) (r : ℕ) (P : Bounds) (t : Bool × Candidates V p d l) :=
  Uniform.Dense (baseline V t.2 P / ((r:ℝ)+1)) (e.markedEvent hj V hd μ hn r t)

def enumerate (u : slots) : Fintype (pairs u) :=
  let _ : Fintype (e.Slot u.val) := @Fintype.ofFinite _ (e.options u.val).2
  inferInstanceAs (Fintype (e.Slot u.val × Circle q₀))

theorem pair_exists (u : slots) : Nonempty (pairs u) :=
  ⟨Classical.choice (e.options u.val).1,1⟩

def totalCost (V : SAV.AbVar k) (p d l : ℕ) [Fact p.Prime] (P : Bounds) : ℝ :=
  let _ := Fintype.ofFinite (Bool × Candidates V p d l)
  ∑ t : Bool × Candidates V p d l, baseline V t.2 P

theorem select_one (μ : Places k q₀) (hn : 1 < q₀) (P : Bounds) (r : ℕ)
    {η : ℝ} (he : 0 ≤ η) (h : Uniform.Dense η (e.excess hj V hd μ hn l r))
    (hc : totalCost V p d l P ≤ η * ((r:ℝ)+1)) :
    ∃ t : Bool × Candidates V p d l, e.overBudget hj V hd μ hn r P t := by
  let _ := Fintype.ofFinite (Bool × Candidates V p d l)
  let _ : ∀ u, Fintype (pairs u) := e.enumerate hj
  let _ : ∀ u, Nonempty (pairs u) := e.pair_exists hj
  let F := e.markedEvent hj V hd μ hn (l := l) r
  have hf : ∀ z, e.excess hj V hd μ hn l r z → ∃ t, F t z := by
    rintro z ⟨b,N,hw,hr⟩
    exact ⟨⟨b,N⟩,hw,hr⟩
  obtain ⟨t,ht⟩ := one_test F (h.prob_lt he) hf (r := r)
    (fun t => baseline V t.2 P) hc
  refine ⟨t,?_⟩
  rw [← div_lt_iff₀ (by positivity : 0 < (r:ℝ)+1),Uniform.uniform,
    lt_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at ht
  unfold overBudget Uniform.Dense
  rw [Nat.card_eq_fintype_card (α := ∀ u, pairs u)]
  exact ht

end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.select_one
