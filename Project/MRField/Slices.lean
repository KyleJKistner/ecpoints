import MRField.AxisSplit

/-!
# A positive-density conditional product of actual prime choices

First freeze every coordinate outside the selected directions. Then
freeze the readings from each selected coordinate to that fixed
support. Both choices preserve the density threshold.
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

namespace Experiment
open Symbols Finset
open scoped BigOperators
variable (e : Experiment s c E x U a b i J ε) {I : Type} [Fintype I]

variable {l : ℕ}

namespace Axes
variable {e} (r : e.Axes l)


abbrev Cell (α : r.Outside → (Arch.number k)ˣ) (y : r.Readings) (u : Fin l) :=
  Choice s c U i (r.which u) α (y u)

abbrev Product (α : r.Outside → (Arch.number k)ˣ) (y : r.Readings) :=
  ∀ u, r.Cell α y u

def plug (v : r.Rest) {α : r.Outside → (Arch.number k)ˣ} {y : r.Readings}
    (z : r.Product α y) : e.Vector :=
  r.combine (v,fun u => (z u).val)

theorem freeze {P : e.Vector → Prop} (hp : Uniform.Dense ε P) :
    ∃ v : r.Rest, Uniform.Dense ε (fun z : r.Options => P (r.combine (v,z))) := by
  let _ (t : e.T) : Fintype (e.Slot t) := @Fintype.ofFinite _ (e.options t).2
  let _ (j : Fin l) : Fintype (New s c U i (r.which j)) :=
    @Fintype.ofFinite _ (e.availability (r.present j)).2
  exact hp.choose ((Equiv.sigmaEquivProd r.Rest r.Options).trans r.combine)

theorem condition {P : e.Vector → Prop} (v : r.Rest)
    (hp : Uniform.Dense ε (fun z : r.Options => P (r.combine (v,z))))
    (α : r.Outside → (Arch.number k)ˣ) :
    ∃ y : r.Readings, Uniform.Dense ε (fun z : r.Product α y => P (r.plug v z)) := by
  let _ (j : Fin l) : Fintype (New s c U i (r.which j)) :=
    @Fintype.ofFinite _ (e.availability (r.present j)).2
  let p (u : Fin l) (w : New s c U i (r.which u)) := atSlot n α w
  exact hp.choose (Uniform.splitReadings p)

theorem slice {P : e.Vector → Prop} (hp : Uniform.Dense ε P) :
    ∃ (v : r.Rest) (α : r.Outside → (Arch.number k)ˣ) (y : r.Readings),
      (∀ u, Pole s.S (r.old v u) (α u)) ∧
      Uniform.Dense ε (fun z : r.Product α y => P (r.plug v z)) := by
  obtain ⟨v,hv⟩ := r.freeze hp
  obtain ⟨α,hα⟩ := r.poles v
  obtain ⟨y,hy⟩ := r.condition v hv α
  exact ⟨v,α,y,hα,hy⟩

end Axes

def event (z : e.Vector) : Prop :=
  target s.s E x (realize (kind s c) s.S U i e.ν e.ready.uniq z).val

theorem event_dense : Uniform.Dense ε e.event := e.density

theorem event_character (z : e.Vector) :
    e.event z ↔ e.character z ∈ marks k n x ∧ E (e.character z) := Iff.rfl

end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.Axes.slice
