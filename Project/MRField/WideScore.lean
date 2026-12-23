import MRField.RareReport
import MRField.ProfileData

/-! # A finite choice of local score and activity, with rare answers fixed -/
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

abbrev Code (N : Candidates V p d l) := Alphabet (Block N) (budgetSize N)

def boundedCode (hd : d < m+1) (μ : Places k q₀) (hn : 1 < p^(m+1))
    (t : Bool × Candidates V p d l) (u : slots) (w : pairs u) : Code V t.2 :=
  (fun H => ⟨e.optionScore hj V hd μ hn t u w H,
    mem_Icc.mpr (abs_le.mp (gain_bound t.2 H _ _))⟩,decide (enabled V p m d w.1.val))

variable (δ : ℝ)
local notation "mark₀" => e.entry hj
local notation "flags" => e.staticSlot mark₀
local notation "C" => e.boundedCode hj V hd μ hn t
local notation "π₁" => reportCell C δ flags
variable (y : Uniform.Record (reportCell (e.boundedCode hj V hd μ hn t) δ (e.staticSlot (e.entry hj))))
local notation "fibres" => Uniform.Cell π₁ y
local notation "draw" => Uniform.forget π₁ y

theorem wide_active (u : slots) (z w : fibres u) :
    enabled V p m d z.val.1.val ↔ enabled V p m d w.val.1.val := by
  have h := congrArg Prod.snd (report_agree C δ flags y u z w)
  simpa only [boundedCode,decide_eq_decide] using h

theorem wide_score (u : slots) (z w : ∀ u, fibres u) (H : Block t.2) :
    gain t.2 H (signed (e.localModel hj hd hn (draw z)) t.1) (e.point hj μ (draw z) u) =
    gain t.2 H (signed (e.localModel hj hd hn (draw w)) t.1) (e.point hj μ (draw w) u) := by
  rw [← e.option_eq hj hd V μ hn t u (draw z) H,← e.option_eq hj hd V μ hn t u (draw w) H]
  exact congrArg (fun r : Code V t.2 => (r.1 H).val) (report_agree C δ flags y u (z u) (w u))

end Experiment
end Sampling
end MRField

#print axioms MRField.Sampling.Experiment.wide_score
