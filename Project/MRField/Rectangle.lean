import MRField.GoodGrid
import MRField.LocalColors

/-!
# Monochromatic rectangles of genuine arithmetic vertices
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

namespace Panel
variable {r} {P : e.Vector → Prop} (F : r.Panel P) {u j : Fin l}

variable {M : ℕ} {Γ : Type} {τ : ℝ}


abbrev Matrix (M : ℕ) := Uniform.Grid F.OptionAt M

def corner (z : F.Matrix M) (u : Fin l → Fin M) : F.Vertex := fun j => z j (u j)

def record (f : F.Vertex → Γ) (z : F.Vertex) : Color n l × Γ := (F.color z,f z)

structure Rectangle (M : ℕ) (f : F.Vertex → Γ) where
  data : F.Matrix M
  apart : ∀ j, Function.Injective (F.prime ∘ data j)
  full : ∀ u, F.favorable (F.corner data u)
  constant : ∀ u v, F.record f (F.corner data u) = F.record f (F.corner data v)

theorem clash_bound (h : e.NoCollisions M τ) (j : Fin l)
    [Fintype (New s c U i (r.which j))] :
    Uniform.prob (fun z : Fin M → F.OptionAt j => ¬ Function.Injective (F.prime ∘ z)) ≤ τ := by
  have ha : ∀ u, Pole s.S (e.places (r.combine (F.rest,r.exists_options.some)) r.fixed u)
      (F.poles u) := by rw [r.places]; exact F.good
  exact (h _ _ (r.present j) _ r.fixed (r.different j) _ ha (F.outgoing j)).le

theorem find [NeZero M] [Fintype Γ] [Nonempty Γ] (he : 0 < ε) (h : e.NoCollisions M τ)
    (hs : (l:ℝ) * τ < (ε / Fintype.card (Color n l × Γ)) ^ (M^l))
    (f : F.Vertex → Γ) : Nonempty (F.Rectangle M f) := by
  let _ (j : Fin l) : Fintype (New s c U i (r.which j)) :=
    @Fintype.ofFinite _ (e.availability (r.present j)).2
  have : ∀ j, Nonempty (F.OptionAt j) := F.option_exists he.le
  have hp : (Fintype.card (Fin l) : ℝ) * τ <
      (ε / Fintype.card (Color n l × Γ)) ^ (M^Fintype.card (Fin l)) := by
    rw [Fintype.card_fin]
    exact hs
  obtain ⟨z,⟨g,hg⟩,hz⟩ := Uniform.find_grid (I := Fin l) (X := F.OptionAt)
    he F.positive (F.record f) (fun _ => F.prime) (fun j => F.clash_bound h j) hp
  exact ⟨⟨z,hz,fun u => (hg u).1,fun u v => (hg u).2.trans (hg v).2.symm⟩⟩

end Panel
end Axes
end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.Axes.Panel.find
