import MRField.MarkedEndpoint
import MRField.WindowFamily

/-!
# A stabilized obstruction at the selected precision

The sequence, option sets and event come from actual global characters.
Both the finite alphabet and the marking of the primes are arbitrary.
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


open Arrays MRChecks.Relabel MRChecks.Tags MeasureTheory
open MRChecks.Patterns MRChecks.Blocks
namespace Series.Window
variable {f : Character k → Finset ℕ} {d colors l cap : ℕ}
    (W : Window s c E f a b J ε p d colors l cap)
    (he : 0 < ε) (hn : 1 < n) (menu : ℕ → Fin W.count → Menu L n)
    {Γ Λ : Type} [Fintype Γ] [Fintype Λ]


abbrev series := W.family.rich (half_pos (half_pos he)) hn menu

variable (r : (W.series he hn menu).Program Γ Λ)
    (palette : Γ → Fin W.count → Fin colors) (q : Vertex (Fin W.count))

def obstruction :=
  let S := description (L := Λ) palette
  let T := W.series he hn menu
  ∃ (g : Filter ℕ) (_hg : g.NeBot) (le : g ≤ atTop)
    (θ : ProbabilityMeasure (Records W.count Γ Λ)) (lim : Tendsto (T.law r) g (𝓝 θ)),
    ε/2/2 ≤ (θ : Measure (Records W.count Γ Λ)).real (S.B q) ∧
    ∃ (i : S.Γ) (R : MRChecks.ArrayData.Refinement (M := W.M) S
      (fun σ h => (T.symmetric r palette σ h).filter_mono le) lim q p cap i),
      Fixed S.flag R ∧
      ∀ H : W.family.Paired (half_pos (half_pos he)) hn menu r g S.flag R S.B p W.schedule cap
          (S.palette i),
        ¬ Nonempty (MRChecks.Single.Evidence S q H.modules (T.law r) g)

theorem obstructed (ho : 2 < p) : W.obstruction he hn menu r palette q := by
  let S := description (L := Λ) palette
  let T := W.series he hn menu
  obtain ⟨g,hg,le,θ,lim,hθ,i,R,fixed,fail⟩ :=
    T.stabilized r palette q W.schedule ho W.large W.strict
  refine ⟨g,hg,le,θ,lim,hθ,i,R,fixed,fun H h => ?_⟩
  have small : ∀ j, 2 ≤ W.schedule.n j := fun j => by have := W.enough j; omega
  have sub : R.event q ≤ᵐ[(θ : Measure (Records W.count Γ Λ))] S.B q := by
    filter_upwards [R.sub q] with w hw
    exact fun hr => (hw hr).1.1
  obtain ⟨lp,rp⟩ := MRChecks.Single.both S q H.modules lim h.some R sub
  exact fail (W.family.endpoint (half_pos (half_pos he)) hn menu r lim le fixed
    (MRChecks.ArrayLaw.regular S (fun σ h => (T.symmetric r palette σ h).filter_mono le) lim)
    small H lp rp)

end Series.Window
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Window.obstructed
