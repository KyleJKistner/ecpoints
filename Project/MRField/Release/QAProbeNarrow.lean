import MRField.Release.QAProbeApplication
import MRField.Widen

/-! Restrict a catalogue to a stronger vertex event. The character,
prime, marked option and the archive are the same. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace QAProbe
open MRField MRField.Sampling MRField.Sampling.Experiment.Axes.Panel
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Sites MRField.Euler
open MRField.Primes.Cells MRField.Symbols Local Finset IntermediateField
open MRChecks.Layout MRChecks.Cochains
open scoped Classical

variable {k : Type} [Field k] [NumberField k]
  {L K : IntermediateField ℚ ℂ} [NumberField L] [NumberField K] {h : Arch.number k ≤ L}
  {n p : ℕ} [Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {a b U ε : ℝ} {x i J l t B : ℕ} {E : Character k → Prop}
  {e : Experiment s c E x U a b i J ε} {r : e.Axes l}
  (F : r.Panel e.event)
  {Λ : Type} {W : Plan p l Λ}

open MRField.Phase MRChecks.Fresh Catalogue
namespace Batch
variable {E' : Character k → Prop} (step : ∀ χ, E χ → E' χ)
    (R : Batch (F.widen step) W t)

def narrow : Batch F W t where
  Aux := R.Aux
  ok := R.ok
  data := R.data
  digits := R.digits

theorem narrow_valid (j : R.Index) (ok : R.Valid j) :
    (R.narrow F step).Valid j := ⟨ok.lc,ok.inertia,ok.quiet⟩

variable [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W]
theorem narrow_catalogue : (R.narrow F step).catalogue = R.catalogue := rfl

end Batch
end QAProbe
#print axioms QAProbe.Batch.narrow
#print axioms QAProbe.Batch.narrow_valid
#print axioms QAProbe.Batch.narrow_catalogue
