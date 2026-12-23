import MRField.SeenBox
import MRField.ArrayCollisions
import MRField.MarkedStep

/-! # Realizing the complete support with distinct underlying primes after marking -/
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


open Arrays MeasureTheory MRChecks MRChecks.Tags MRChecks.Relabel MRChecks.Patterns
namespace Series.Family
variable {T : Series s c E a b J ε} {l colors M : ℕ} (D : T.Family l)
    (he : 0 < ε) (hn : 1 < n) (menu : ℕ → Fin l → Menu L n)
    {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
    (r : (D.rich he hn menu).Program Γ Λ) (palette : Γ → Fin l → Fin colors)
    (q : Vertex (Fin l)) {g : Filter ℕ}
    {θ : ProbabilityMeasure (Records l Γ Λ)}
    (lim : Tendsto ((D.rich he hn menu).law r) g (𝓝 θ))
local notation "S" => description (L := Λ) palette
local notation "μ" => (θ : Measure (Records l Γ Λ))
local notation "Z" => D.rich he hn menu


def separated (d : ℕ) (z : Uniform.Grid ((Z).X d) M) :=
  Uniform.separate (X := (D.sequence he).X d) (fun _ => (D.panels d).prime)
    ((D.mark he hn menu).grid d z)

theorem rare_repeat {f : Fin l → Fin M → ℕ} (hf : ∀ j, Function.Injective (f j)) :
    Tendsto (fun d => (draw ((Z).X d)).real
      {z | ¬ D.separated he hn menu d (subgrid ((Z).X d) f z)}) atTop (𝓝 0) := by
  refine (D.collision he hn hf).congr (fun d => ?_)
  exact ((D.mark he hn menu).grid_prob d hf (fun z =>
    ¬ Uniform.separate (X := (D.sequence he).X d) (fun _ => (D.panels d).prime) z)).symm

include lim in
theorem seen_boxes (le : g ≤ atTop)
    {α : MRChecks.Tags.Action (S).C μ} {base : Predicate.Family (Fin l) (Records l Γ Λ)}
    (R : Cut α q base) (w : Γ) (selected : ∀ y, R.event y ≤ᵐ[μ] (S).code w y) :
    ∀ᶠ d in g, ∀ H v, v ∈ seen (S).flag R H →
      ∃ z, D.separated he hn menu d z ∧ (Z).Complete r (seen (S).flag R) w H v d z := by
  apply eventually_all.mpr
  intro H
  apply eventually_all.mpr
  intro v
  by_cases hv : v ∈ seen (S).flag R H
  · exact ((Z).realize_seen r palette q lim R w selected (D.separated he hn menu)
      (fun f hf => (D.rare_repeat he hn menu hf).mono_left le) hv).mono (fun _ h _ => h)
  exact Eventually.of_forall fun _ h => (hv h).elim

end Series.Family
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Family.rare_repeat
#print axioms MRField.Sampling.Series.Family.seen_boxes
