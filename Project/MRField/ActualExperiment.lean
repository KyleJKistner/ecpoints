import MRField.Scenario
import MRField.Wide

/-!
# Reduction to experiments with a proved uniform law
-/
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

open SAV

theorem forced_scenario (V : AbVar k) (s : Setup h (p^(m+1))) (ho : 2 < p)
    (hf : ¬ QuestionA V p (m+1)) : scenario V p m s := by
  have hn := ho.trans_le (le_self_pow₀ hp.out.one_lt.le (Nat.succ_ne_zero m))
  have := Auxiliary.complex s.primitive hn
  exact forced V s (fun _ hh _ hj => wide _ _ hh hj) hf

theorem scenario_criterion (V : AbVar k) (p m : ℕ) [hp : Fact p.Prime] (ho : 2 < p)
    (no : ∀ (L : IntermediateField ℚ ℂ) [NumberField L] (h : Arch.number k ≤ L)
      (s : Setup h (p^(m+1))), ¬ scenario V p m s) :
    QuestionA V p (m+1) := by
  obtain ⟨L,hL,h,⟨s⟩⟩ := Auxiliary.basic (Arch.number k) (p^(m+1))
  exact Classical.byContradiction fun hf => no L h s (forced_scenario V s ho hf)

end Sampling
end MRField
#print axioms MRField.Sampling.forced_scenario
#print axioms MRField.Sampling.scenario_criterion
