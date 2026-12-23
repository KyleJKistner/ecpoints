import MRField.SoloTest

/-! # The active flag, every local gain, and the small fixed primes -/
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

def padding (u : slots) : pairs u := Classical.choice (e.pair_exists hj u)

def optionScore (hd : d < m+1) (μ : Places k q₀) (hn : 1 < p^(m+1))
    (t : Bool × Candidates V p d l) (u : slots) (w : pairs u) (H : Block t.2) :=
  gain t.2 H (signed (e.localModel hj hd hn (update (e.padding hj) u w)) t.1)
    (μ.point w.1.val)

def profile (hd : d < m+1) (μ : Places k q₀) (hn : 1 < p^(m+1))
    (t : Bool × Candidates V p d l) (u : slots) (w : pairs u) :
    Option (pairs u) × Bool × (Block t.2 → ℤ) :=
  (if frozen u.val.val then some w else none,decide (enabled V p m d w.1.val),
    e.optionScore hj V hd μ hn t u w)

theorem determines_at {z y : ∀ u, pairs u} (u : slots) (he : z u = y u) (b : Bool) :
    let v := e.point hj μ z u
    ∀ g ∈ groupAt k v, signed (e.localModel hj hd hn z) b v g =
      signed (e.localModel hj hd hn y) b v g := by
  intro v g hg
  have h := e.model_same hj hd hn u he v (μ.atPoint _) g hg
  cases b
  · exact h
  · exact congrArg Inv.inv h

theorem option_eq (u : slots) (z : ∀ v, pairs v) (H : Block t.2) :
    e.optionScore hj V hd μ hn t u (z u) H =
      gain t.2 H (signed (e.localModel hj hd hn z) t.1) (e.point hj μ z u) := by
  symm
  exact gain_same _ _ _ _ _ (e.determines_at hj hd μ hn u
    (y := update (e.padding hj) u (z u)) (update_self ..).symm t.1)

end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.option_eq
