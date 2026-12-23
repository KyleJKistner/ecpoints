import MRField.RankEscape
import MRField.MarkedPanel

/-! # Forgetting extra vertex predicates without resampling a single prime -/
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
variable {l : ℕ} {E' : Character k → Prop} (e : Experiment s c E x U a b i J ε)
    (step : ∀ χ, E χ → E' χ)

def widen (step : ∀ χ, E χ → E' χ) : Experiment s c E' x U a b i J ε where
  ν := e.ν
  fixed := e.fixed
  T := e.T
  ready := e.ready
  degrees := e.degrees
  options := e.options
  density := by
    let _ (t : e.T) : Fintype (e.Slot t) := @Fintype.ofFinite _ (e.options t).2
    exact e.event_dense.weaken
      (Q := fun z => e.character z ∈ marks k n x ∧ E' (e.character z))
      (fun z hz => ⟨hz.1,step _ hz.2⟩)
  scale := e.scale

theorem widen_event (z : e.Vector) (hz : e.event z) : (e.widen step).event z :=
  ⟨hz.1,step _ hz.2⟩

namespace Axes
variable {e} (r : e.Axes l)

def widen (step : ∀ χ, E χ → E' χ) : (e.widen step).Axes l :=
  ⟨r.which,r.order,r.present⟩

namespace Panel
variable {r} (F : r.Panel e.event)

def widen (step : ∀ χ, E χ → E' χ) : (r.widen step).Panel (e.widen step).event where
  rest := F.rest
  poles := F.poles
  outgoing := F.outgoing
  good := F.good
  dense := by
    let _ (j : Fin l) : Fintype (F.OptionAt j) := @Fintype.ofFinite _ (F.option_finite j)
    exact F.positive.weaken (Q := fun z => (e.widen step).event (F.put z))
      (fun z h => e.widen_event step (F.put z) h)

theorem widen_favorable (z : F.Vertex) (hz : F.favorable z) : (F.widen step).favorable z :=
  e.widen_event step _ hz

theorem widen_char (z : F.Vertex) : (F.widen step).χ z = F.χ z := rfl

theorem widen_mark (hn : 1 < n) (j : Fin l) (M : Menu L n)
    (w : F.Marked hn j M) : (F.widen step).unmark hn j M w = F.unmark hn j M w := rfl

end Panel
end Axes
end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.Axes.Panel.widen
#print axioms MRField.Sampling.Experiment.Axes.Panel.widen_mark
