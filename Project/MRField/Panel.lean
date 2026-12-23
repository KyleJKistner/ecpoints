import MRField.AssembledGrid

/-!
# A conditioned grid for a dense vertex event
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

variable {v : r.Rest} {α : r.Outside → (Arch.number k)ˣ} {y : r.Readings}


structure Panel (P : e.Vector → Prop) where
  rest : r.Rest
  poles : r.Outside → (Arch.number k)ˣ
  outgoing : r.Readings
  good : ∀ u, Pole s.S (r.old rest u) (poles u)
  dense : Uniform.Dense ε (fun z : r.Product poles outgoing => P (r.plug rest z))

theorem panel {P : e.Vector → Prop} (h : Uniform.Dense ε P) :
    Nonempty (r.Panel P) := by
  obtain ⟨v,α,y,ha,hd⟩ := r.slice h
  exact ⟨⟨v,α,y,ha,hd⟩⟩

theorem actual : Nonempty (r.Panel e.event) := r.panel e.event_dense

namespace Panel
variable {r} {P : e.Vector → Prop} (F : r.Panel P)

abbrev OptionAt (j : Fin l) := r.Cell F.poles F.outgoing j
abbrev Vertex := ∀ j, F.OptionAt j
def put (z : F.Vertex) := r.plug F.rest z
def χ (z : F.Vertex) := e.character (F.put z)
def favorable (z : F.Vertex) := P (F.put z)

theorem positive : Uniform.Dense ε F.favorable := F.dense

theorem vertex (he : 0 ≤ ε) : ∃ z, F.favorable z :=
  F.positive.nonempty he

theorem option_exists (he : 0 ≤ ε) (j : Fin l) : Nonempty (F.OptionAt j) :=
  ⟨(F.vertex he).choose j⟩

theorem option_finite (j : Fin l) : Finite (F.OptionAt j) := by
  have := (e.availability (r.present j)).2
  exact Subtype.finite

theorem many (hn : 1 < n) {D : ℝ} (ht : Stock s a D U i) (j : Fin l) :
    D^i ≤ (Nat.card (F.OptionAt j) : ℝ) := by
  let _ := @Fintype.ofFinite _ (e.availability (r.present j)).2
  have ha : ∀ u, Pole s.S (e.places (r.combine (F.rest,r.exists_options.some)) r.fixed u)
      (F.poles u) := by rw [r.places]; exact F.good
  exact e.stock_point hn ht _ (r.present j) r.fixed (r.different j) ha (F.outgoing j)

theorem frozen (hn : 1 < n) (z z' : F.Vertex) (u : r.Outside) :
    (Arch.idele k (F.χ z)).component (r.old F.rest u).place =
    (Arch.idele k (F.χ z')).component (r.old F.rest u).place := by
  simp only [χ,character,MulEquiv.apply_symm_apply,put]
  exact r.same hn F.good z z' u

theorem on_reserve (hn : 1 < n) (z z' : F.Vertex) (w : Place (Arch.number k))
    (hw : w ∈ region s.S) :
    (Arch.idele k (F.χ z)).component w = (Arch.idele k (F.χ z')).component w := by
  simp only [χ,character,MulEquiv.apply_symm_apply,put,r.reserved hn _ _ _ hw]

theorem favorable_iff (F : r.Panel e.event) (z : F.Vertex) :
    F.favorable z ↔ F.χ z ∈ marks k n x ∧ E (F.χ z) := e.event_character _

end Panel
end Axes
end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.Axes.Panel.frozen
#print axioms MRField.Sampling.Experiment.Axes.Panel.many
