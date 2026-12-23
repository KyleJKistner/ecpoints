import MRField.JointSupply

/-!
# Orthogonality to every product of face tests

The old event O need not be a cylinder. Only its invariance outside
a finite set of tags and the simultaneous coverage condition are used.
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


open Arrays Phase Experiment.Axes.Panel Finset
open MRChecks.Relabel MRChecks.Tags MeasureTheory
namespace Series.Family
variable {T : Series s c E a b J ε} {l : ℕ} (D : T.Family l)
    (he : 0 < ε) (hn : 1 < n) (menu : ℕ → Fin l → Menu L n)
    {C δ : ℝ} {d M : ℕ} {z : Fin l} {K : Finset (Fin l)}
    {q u : Vertex (Fin l)}
    {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
    {A₀ F Z U₀ : Set (Records l Γ Λ)} {S V W : Finset (Tag (Fin l))} [NeZero m]
    (r : (D.rich he hn menu).Program Γ Λ)

open MRChecks.Approximation MRChecks.Predicate

open scoped MeasureTheory
variable {g : Filter ℕ} [g.NeBot] {θ : ProbabilityMeasure (Records l Γ Λ)}
    (lim : Tendsto ((D.rich he hn menu).law r) g (𝓝 θ))
    {O : Set (Records l Γ Λ)} {keep₀ : Finset (Tag (Fin l))}


include lim in
theorem preserves (q u : Vertex (Fin l)) (J₀ : Finset (Fin l)) (t : Doubles J₀) :
    ∀ A₁, MeasurableSet A₁ →
      (θ : Measure (Records l Γ Λ)) (moved q u J₀ t ⁻¹' A₁) = (θ : Measure (Records l Γ Λ)) A₁ := by
  apply MRChecks.Compact.symmetry lim (closed_moved q u J₀ t)
  refine Eventually.of_forall fun d => ?_
  unfold moved
  rw [← action_eq (directed q u t.val)]
  exact ((r d).rules ((D.rich he hn menu).event d)).symmetric (directed q u t.val)

include lim in
theorem moment (le : g ≤ atTop) (hc : 2 ≤ C) (B₀ : Masks q K A₀) (hz : z ∈ K)
    (length : 0 < (K.erase z).card)
    (hF : F ∈ tests (Fin l) (Output Γ Λ) S)
    (hU : U₀ ∈ tests (Fin l) (Output Γ Λ) W)
    (hO : MeasurableSet O)
    (inv : Invariant (θ : Measure (Records l Γ Λ)) (tests _ _) O keep₀)
    (safe : Disjoint keep₀ (avoided q u z))
    (skip : (z,q z) ∉ W) (diff : ∀ j, q j ≠ u j)
    (ho : Disjoint B₀.support (tags u)) (hs : Disjoint S (tags u))
    (cover : (⋂ t, moved q u (K.erase z) t ⁻¹' O) ≤ᵐ[(θ : Measure (Records l Γ Λ))] U₀)
    (rep : D.Represented he hn menu r m p C q u K z S F U₀) :
    MRChecks.Sampling.attainable p (∫ v in A₀,
      MRChecks.Cylinder.centered F O (1/(p:ℝ)) v ∂(θ : Measure (Records l Γ Λ))) := by
  refine trials A₀ F (moved q u (K.erase z)) U₀ lim length B₀.cylinder.1 hF.1 hO
    generated inv safe (fun _ _ h => h.1) (closed_moved _ _ _) hU.1 cover
    (D.preserves he hn menu r lim q u _) ?_
  intro V' Z' disj cz δ' hd
  exact (D.supply he hn menu r hc B₀ hz hF hU skip diff ho hs rep disj cz hd).filter_mono le

end Series.Family
end Sampling
end MRField

#print axioms MRField.Sampling.Series.Family.moment
