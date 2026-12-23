import MRField.Axes

/-!
# Separating the fixed and selected coordinates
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


def pos : Fin l ↪ e.T where
  toFun j := e.entry (r.present j)
  inj' _ _ h := r.order.injective (Prod.mk.inj (Sum.inr.inj (congrArg Subtype.val h))).1

abbrev Outside := ↥((Set.range r.pos)ᶜ : Set e.T)

def fixed : r.Outside ↪ e.T := ⟨Subtype.val,Subtype.val_injective⟩

theorem different (j : Fin l) (u : r.Outside) : r.fixed u ≠ e.entry (r.present j) :=
  fun h => u.prop ⟨j,h.symm⟩

def index : Fin l ⊕ r.Outside ≃ e.T :=
  (Equiv.sumCongr (Equiv.ofInjective r.pos r.pos.injective) (Equiv.refl r.Outside)).trans
    (Equiv.Set.sumCompl (Set.range r.pos))

abbrev Rest := ∀ t : r.Outside, e.Slot (r.fixed t)
abbrev Options := ∀ j : Fin l, New s c U i (r.which j)
abbrev Readings := Fin l → GroupOf r.Outside n

def combine : r.Rest × r.Options ≃ e.Vector :=
  ((Equiv.prodComm _ _).trans
    (Equiv.sumPiEquivProdPi (fun z => e.Slot (r.index z))).symm).trans
      (Equiv.piCongrLeft e.Slot r.index)

@[simp] theorem selected (v : r.Rest) (z : r.Options) (j : Fin l) :
    r.combine (v,z) (r.pos j) = z j :=
  Equiv.piCongrLeft_sumInl e.Slot r.index z v j

@[simp] theorem constant (v : r.Rest) (z : r.Options) (u : r.Outside) :
    r.combine (v,z) (r.fixed u) = v u :=
  Equiv.piCongrLeft_sumInr e.Slot r.index z v u

def old (v : r.Rest) (u : r.Outside) := (v u).val.1

@[simp] theorem places (v : r.Rest) (z : r.Options) :
    e.places (r.combine (v,z)) r.fixed = r.old v := by
  funext u
  simp only [Experiment.places,Function.comp_apply,site,constant,old]

theorem poles (v : r.Rest) :
    ∃ α : r.Outside → (Arch.number k)ˣ, ∀ u, Pole s.S (r.old v u) (α u) :=
  Classical.axiomOfChoice fun u => s.fixed.pole (v u).prop.2

theorem exists_options : Nonempty r.Options :=
  ⟨fun j => (e.availability (r.present j)).1.some⟩

theorem retained (v : r.Rest) (j : Fin l) : Other s.S (r.old v) U x i (r.which j) := by
  have h := e.other (r.exists_options.some |> (fun z => r.combine (v,z)))
    (r.present j) r.fixed (r.different j)
  rwa [places] at h

end Axes
end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.Axes.retained
