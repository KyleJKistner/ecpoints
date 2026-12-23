import MRField.WindowFailure
import MRField.FiniteTests
import MRField.BatchQuestions

/-! # One finite list of questions covering all labels, possible tables and directions -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10500
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m t d l cap colors q n r R : ℕ} [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {A : Type} {c : Atom (Arch.number k) (p^(m+1)) → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {V : SAV.AbVar k}


namespace Series.Window
open Arrays ChangeLattice QAInterp
attribute [local instance 5000] pieceAdd pieceModule

open MRChecks.Layout MRField.FinitePair
variable {I : Type} (P : I → Bool → QADuality.Piece V p t)

abbrev TrialIndex (l q r B : ℕ) := Σ w : I, Σ a : trials P l q r B w, a.View

theorem finiteIndex [Finite I] (l q r B : ℕ) : Finite (TrialIndex P l q r B) := by
  let _ := finite_alphabet P q r
  let _ : ∀ w : I, Finite (trials P l q r B w) := fun _ => Candidate.finite
  let _ : ∀ w : I, ∀ a : trials P l q r B w, Finite a.View := fun _ a => Candidate.View.finite a
  unfold TrialIndex
  infer_instance

variable (build : ∀ w (a : trials P l q r B w), a.Test p)
    (y : TrialIndex P l q r B)

abbrev plans : Plan p l (Alphabet P q r) := y.2.2.plan (build y.1 y.2.1)

theorem plan_finite :
    Module.Finite (ZMod p) (plans P build y).V ∧
    Module.Finite (ZMod p) (plans P build y).W := by
  have := (P y.1 false).finite (r+2)
  exact (build y.1 y.2.1).finite_plan y.2.2.split

theorem finite_V : Module.Finite (ZMod p) (plans P build y).V := (plan_finite P build y).1
theorem finite_W : Module.Finite (ZMod p) (plans P build y).W := (plan_finite P build y).2

end Series.Window
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Window.finiteIndex
#print axioms MRField.Sampling.Series.Window.plan_finite
