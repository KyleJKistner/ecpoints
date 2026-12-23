import MRField.ReserveTransfer
import MRField.Resample

/-! # Independent local labels for any event detected away from the reserve -/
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
variable (hj : Sum.inr (j,none) ∈ e.T)

abbrev Retained (t : e.T) := {v : e.T // v ≠ t}

def others (t : e.T) : e.Retained t ↪ e.T := ⟨Subtype.val,Subtype.val_injective⟩

def poleFor (t : e.T) (x : e.Slot t) : (Arch.number k)ˣ :=
  Classical.choose (s.fixed.pole x.prop.2)

theorem is_pole (t : e.T) (x : e.Slot t) : Pole s.S x.val.1 (e.poleFor t x) :=
  Classical.choose_spec (s.fixed.pole x.prop.2)

def polesFor (t : e.T) (z : e.Vector) (v : e.Retained t) := e.poleFor v.val (z v.val)

def readings (t : e.T) (z : e.Vector) (ψ : Character k) :=
  labels (e.places z (e.others t)) (e.polesFor t z) (Arch.idele k ψ)

theorem independent_labels (hn : 1 < n)
    (d : I ↪ e.T) (ho : ∀ v, d v ≠ e.entry hj)
    (Q : e.Vector → (I → qbar) → Prop)
    {P : e.Vector → Prop} {η : ℝ} (he : 0 ≤ η) (hd : Uniform.Dense η P)
    (cover : ∀ z w, P (e.vary z hj w) → Q z
      (labels (e.places z d) (fun v => e.poleFor (d v) (z (d v)))
        (Arch.idele k (e.character (e.vary z hj w))))) :
    ∃ y : GroupOf I n,
      Uniform.Dense (η - 8*width i) (fun z => Q z (values y)) := by
  let ft (t : e.T) : Fintype (e.Slot t) := @Fintype.ofFinite _ (e.options t).2
  let _ (t : e.T) : Nonempty (e.Slot t) := (e.options t).1
  let t := e.entry hj
  let _ : Fintype (New s c U i j) := ft (e.entry hj)
  let read := fun (z : e.Vector) w => labels (e.places z d)
    (fun v => e.poleFor (d v) (z (d v))) (Arch.idele k (e.character (e.vary z hj w)))
  have law (z : e.Vector) := e.replace hn z hj d ho
    (α := fun v => e.poleFor (d v) (z (d v))) (fun _ => e.is_pole _ _)
  obtain ⟨y,hy⟩ := Uniform.fix_labels (X := e.Slot) t read
    (values (n := n)) Q law (hd.prob_lt he) cover
  refine ⟨y,?_⟩
  rw [Uniform.uniform,lt_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hy
  rw [Uniform.Dense,Nat.card_eq_fintype_card (α := e.Vector)]
  exact hy

end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.independent_labels
