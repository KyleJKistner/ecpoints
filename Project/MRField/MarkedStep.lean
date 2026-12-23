import MRField.ProbeLaw
import MRField.PhaseFinish

/-!
# The arithmetic error term in a finite doubled trial

A representation on a retained history consists of a quotient of
the common arithmetic experiment and a permutation law on its fiber.
All counting comparisons are conclusions of the theorem.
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


open Arrays Phase Experiment.Axes.Panel
open MRChecks.Relabel MRChecks.Tags MeasureTheory

theorem same_uniform {X : Type} {a b : Fintype X}
    {keep : X → Prop} {label : X → ZMod p} {score : X → ℝ} {δ : ℝ}
    (h : @UniformLabel p _ X a keep label score δ) :
    @UniformLabel p _ X b keep label score δ := by
  rw [Subsingleton.elim b a]
  exact h

namespace Series.Family
variable {T : Series s c E a b J ε} {l : ℕ} (D : T.Family l)
    (he : 0 < ε) (hn : 1 < n) (menu : ℕ → Fin l → Menu L n)
    {C δ : ℝ} {d : ℕ} {z : Fin l}

abbrev rich := (D.mark he hn menu).enlarge

theorem arithmetic [NeZero m]
    (budget : Budget L m (T.cutoff (D.stage d)) (T.height (D.stage d)) C (T.index (D.stage d)))
    (ha : Ample (T.cutoff (D.stage d)) (2*C^2) (T.index (D.stage d)))
    (hd : 4 * tolerance L (T.index (D.stage d)) ≤ δ)
    (label : (D.rich he hn menu).X d z → ZMod p)
    (score : (D.rich he hn menu).X d z → ℝ)
    (hw : (D.panels d).Readable hn z (menu d z) m C label score) :
    UniformLabel (fun _ => True) label score δ := by
  have : Nonempty ((D.panels d).Marked hn z (menu d z)) :=
    (D.rich he hn menu).nonempty d z
  exact same_uniform (hw.bound budget ha hd)

end Series.Family
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Family.arithmetic
