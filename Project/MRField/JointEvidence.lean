import MRField.JointMoment

/-!
# All cylinders and the passage to the support step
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


open MRChecks.ReadStep MRChecks.Patch
variable {base goal : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ)}

def Eligible (p : ℕ) [Fact p.Prime] (θ : ProbabilityMeasure (Records l Γ Λ))
    (q u : Vertex (Fin l)) (K : Finset (Fin l)) (z : Fin l)
    (S : Finset (Tag (Fin l))) (F O : Set (Records l Γ Λ)) :=
  ∃ (m : ℕ) (C : ℝ) (W : Finset (Tag (Fin l))) (U₀ : Set (Records l Γ Λ)),
    NeZero m ∧ 2 ≤ C ∧ (z,q z) ∉ W ∧ U₀ ∈ tests _ _ W ∧
    (⋂ t, moved q u (K.erase z) t ⁻¹' O) ≤ᵐ[(θ : Measure (Records l Γ Λ))] U₀ ∧
    D.Represented he hn menu r m p C q u K z S F U₀

theorem alternatives (q : Vertex (Fin l)) (V : Finset (Tag (Fin l))) :
    ∃ u, (∀ i, q i ≠ u i) ∧ Disjoint V (tags u) := by
  let u := fun _ : Fin l => V.sup Prod.snd + (univ.sup q) + 1
  refine ⟨u,fun i => ?_,Finset.disjoint_left.mpr ?_⟩
  · have := le_sup (f := q) (mem_univ i)
    unfold u; omega
  rintro ⟨j,n⟩ hv hn'
  obtain rfl := (member _ _ _).mp hn'
  have := le_sup (f := Prod.snd) hv
  change V.sup Prod.snd + univ.sup q + 1 ≤ V.sup Prod.snd at this
  omega

include lim in
theorem evidence (le : g ≤ atTop) (frame : Frame V q K)
    (length : 2 ≤ K.card)
    {A' : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ Λ))}
    (reg : Regular A' V base)
    (omit_o : (frame.o,q frame.o) ∉ S) (hF : F ∈ tests _ _ S)
    (force : test base q frame.a (need frame) ∩ goal q ≤ᵐ[(θ : Measure (Records l Γ Λ))] F)
    (valid : ∀ u, (∀ i, q i ≠ u i) → Disjoint (keep frame ∪ S) (tags u) →
      D.Eligible he hn menu r p θ q u K frame.z S F (test base q frame.a (old frame))) :
    Nonempty (Evidence (tests _ _) (θ : Measure (Records l Γ Λ)) base goal frame p) := by
  refine ⟨⟨F,⟨S,omit_o,hF⟩,force,?_⟩⟩
  intro A₀ hA
  obtain ⟨B₀⟩ := Phase.group (K := K) hA
  obtain ⟨u,diff,hu⟩ := alternatives q (keep frame ∪ S ∪ B₀.support)
  obtain ⟨hs,ho⟩ := disjoint_union_left.mp hu
  obtain ⟨m,C,W,U₀,h₀,hc,skip,hU,cover,rep⟩ := valid u diff hs
  have hk := disjoint_union_left.mp hs
  have len : 0 < (K.erase frame.z).card := by rw [card_erase_of_mem frame.hz]; omega
  exact D.moment he hn menu r lim le hc B₀ frame.hz len hF hU
    (MRChecks.Patch.meas reg _ _ _) (MRChecks.ReadStep.fixed frame reg)
    (disjoint_insert_right.mpr ⟨misses frame,hk.1⟩) skip diff ho hk.2 cover rep

end Series.Family
end Sampling
end MRField

#print axioms MRField.Sampling.Series.Family.evidence
