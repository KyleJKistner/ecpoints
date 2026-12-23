import MRField.FiniteObstruction
import MRField.SeenPlaces

/-! # A single marked prime array realizing the entire support of a stabilized refinement -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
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


open Arrays MRChecks.Relabel MRChecks.Tags MeasureTheory
open MRChecks.Patterns MRChecks.Blocks
namespace Series.Window
variable {f : Character k → Finset ℕ} {d colors l cap : ℕ}
    (W : Window s c E f a b J ε p d colors l cap)
    (he : 0 < ε) (hn : 1 < n) (menu : ℕ → Fin W.count → Menu L n)
    {Γ Λ : Type} [Fintype Γ] [Fintype Λ]



variable (r : (W.series he hn menu).Program Γ Λ)
    (palette : Γ → Fin W.count → Fin colors) (q : Vertex (Fin W.count))


local notation "S" => description (L := Λ) palette
local notation "Z" => W.series he hn menu
local notation "e₀" => half_pos (half_pos he)

structure Stage where
  g : Filter ℕ
  [hg : g.NeBot]
  le : g ≤ atTop
  θ : ProbabilityMeasure (Records W.count Γ Λ)
  lim : Tendsto ((Z).law r) g (𝓝 θ)
  i : Γ
  cut : MRChecks.ArrayData.Refinement (M := W.M) (S)
    (fun σ h => ((Z).symmetric r palette σ h).filter_mono le) lim q p cap i
  stable : Fixed (S).flag cut
  a₀ : ℕ
  z : ∀ j, (Z).X a₀ j
  event : (Z).event a₀ z
  label : (r a₀).paint z = i
  seen₀ : (r a₀).value ∅ z (fun j => z j.val) ∈ seen (S).flag cut ∅
  boxes : ∀ H v, v ∈ seen (S).flag cut H →
    ∃ Y, W.family.separated e₀ hn menu a₀ Y ∧ (Z).Complete r (seen (S).flag cut) i H v a₀ Y
  fails : ∀ H : W.family.Coupled e₀ hn menu r g (S).flag cut (S).B p W.schedule cap
      ((S).palette i),
    ¬ H.covers W.family e₀ hn menu r ((r a₀).value ∅ z (fun j => z j.val))

attribute [instance] Stage.hg

theorem stage_exists (ho : 2 < p) : Nonempty (W.Stage he hn menu r palette q) := by
  obtain ⟨g,hg,le,θ,lim,_,i,R,stable,fail⟩ := W.finite_obstructed he hn menu r palette q ho
  have sub : ∀ y, R.event y ≤ᵐ[(θ : Measure (Records W.count Γ Λ))] (S).code i y := by
    intro y
    filter_upwards [R.sub y] with ω hω
    exact fun h => (hω h).2
  have all := W.family.seen_boxes e₀ hn menu r palette q lim le R i sub
  obtain ⟨a₀,⟨z,hz,hc,hv,no⟩,ok⟩ := (fail.and all).exists
  exact ⟨⟨g,le,θ,lim,i,R,stable,a₀,z,hz,hc,hv,ok,no⟩⟩

end Series.Window
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Window.stage_exists
