import MRField.PrimeFamily
import MRField.Rectangle
import MRField.BlockLaw

/-!
# Collisions disappear on every prescribed finite list of indices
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

open Arrays MeasureTheory
variable {M : ℕ} {τ : ℝ}

private theorem reset {D : Type} (i j : Fintype D) (p : D → Prop) :
    @Uniform.prob D i p = @Uniform.prob D j p := by
  rw [Subsingleton.elim i j]

theorem block_bound [∀ j, Fintype (F.OptionAt j)] [∀ j, Nonempty (F.OptionAt j)]
    (h : e.NoCollisions M τ) :
    Uniform.prob (fun z : F.Matrix M => ¬ Uniform.separate (fun _ => F.prime) z) ≤ l * τ := by
  have h' : ∀ j, Uniform.prob
      (fun z : Fin M → F.OptionAt j => ¬ Function.Injective (F.prime ∘ z)) ≤ τ := by
    intro j
    let _ := @Fintype.ofFinite _ (e.availability (r.present j)).2
    have hz := F.clash_bound h j
    exact le_trans (le_of_eq (reset _ _ _)) hz
  have hh := Uniform.avoid (X := F.OptionAt) (fun _ => F.prime) h'
  rw [Fintype.card_fin] at hh
  exact hh

end Panel
end Axes
end Experiment

namespace Series.Family
open Arrays MeasureTheory
variable {T : Series s c E a b J ε} {l M : ℕ} (D : T.Family l) (he : 0 < ε)

def apart (f : Fin l → Fin M → ℕ) (d : ℕ) (z : Options ((D.sequence he).X d)) : Prop :=
  Uniform.separate (X := (D.sequence he).X d) (fun _ => (D.panels d).prime)
    (subgrid _ f z)

theorem collision (hn : 1 < n) {f : Fin l → Fin M → ℕ}
    (hf : ∀ j, Function.Injective (f j)) :
    Tendsto (fun d => (draw ((D.sequence he).X d)).real {z | ¬ D.apart he f d z}) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun t ht => Eventually.of_forall fun d => ht.trans_le measureReal_nonneg,?_⟩
  intro t ht
  let τ := t / ((l:ℝ)+1)
  have hp : 0 < τ := by unfold τ; positivity
  have ht' : (l:ℝ)*τ < t := by
    have hh := div_mul_cancel₀ t (by positivity : (l:ℝ)+1 ≠ 0)
    change τ * ((l:ℝ)+1) = t at hh
    linarith
  filter_upwards [D.unlikely hn M hp] with d hd
  let X := (D.sequence he).X d
  let test := fun z : Uniform.Grid X M => ¬ Uniform.separate (X := X)
    (fun _ => (D.panels d).prime) z
  have hh := subgrid_prob ((D.sequence he).X d) hf test
  refine lt_of_eq_of_lt hh (lt_of_le_of_lt ?_ ht')
  let _ (j : Fin l) : Fintype ((D.panels d).OptionAt j) := (D.sequence he).count d j
  have : ∀ j, Nonempty ((D.panels d).OptionAt j) := (D.sequence he).nonempty d
  exact (D.panels d).block_bound hd

end Series.Family
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Family.collision
