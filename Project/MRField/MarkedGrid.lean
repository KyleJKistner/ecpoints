import MRField.MarkedCochains

/-!
# Gathering every required finite observation at a single step

An observation supplies the small quotients and matched cochains on
the retained grid. The selection and joint span arguments then prove
the conditional bound on the complete sigma field.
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

open MRChecks.Layout
variable {P : Plan p l Λ} {Ω₀ : Set (Observation P)} {t : MRChecks.Scored.Table l Λ}

open MRChecks.ReadStep MRChecks.Patterns MRChecks.Patch
open scoped MeasureTheory
variable {g : Filter ℕ} [g.NeBot] {θ : ProbabilityMeasure (Records l Γ Λ)}
    (lim : Tendsto ((D.rich he hn menu).law r) g (𝓝 θ))
    {A' : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ Λ))}
    {base goal : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ)}
    {R₀ : Cut A' q base} {O : Record (Fin l) (Records l Γ Λ) Λ}


def GridData (O : Record (Fin l) (Records l Γ Λ) Λ) (R₀ : Cut A' q base)
    (g : Filter ℕ) (frame : Frame R₀.aux q K) (P : Plan p l Λ)
    (F : Set (Records l Γ Λ)) (S : Finset (Tag (Fin l))) (u : Vertex (Fin l)) :=
  ∃ (m : ℕ) (C : ℝ) (W : Finset (Tag (Fin l)))
    (grid : MRChecks.Observed.Grid ((D.rich he hn menu).law r) g O R₀
      (⋂ i, moved q u (K.erase frame.z) i ⁻¹' test R₀.event q frame.a (old frame)) P),
    NeZero m ∧ 2 ≤ C ∧ (frame.z,q frame.z) ∉ W ∧
    MRChecks.Observed.eligible grid ∈ tests _ _ W ∧
    D.Displays he hn menu r m C q u frame.z S F (MRChecks.Observed.eligible grid)
      P (MRChecks.Observed.observed grid)

structure StepData (O : Record (Fin l) (Records l Γ Λ) Λ) (R₀ : Cut A' q base)
    (g : Filter ℕ) (goal : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ))
    (frame : Frame R₀.aux q K) (P : Plan p l Λ) where
  F : Set (Records l Γ Λ)
  S : Finset (Tag (Fin l))
  skip : (frame.o,q frame.o) ∉ S
  mask : F ∈ tests _ _ S
  surface : MRChecks.Surface.Samples frame R₀ ((D.rich he hn menu).law r) g p O (goal q) F
  grids : ∀ u, (∀ i, q i ≠ u i) → Disjoint (keep frame ∪ S) (tags u) →
    D.GridData he hn menu r O R₀ g frame P F S u

include lim in
theorem step (le : g ≤ atTop) (stable : Fixed O R₀)
    (target : Regular A' ∅ goal) (frame : Frame R₀.aux q K)
    (eq : P.J = K.erase frame.z) (length : 2 ≤ K.card) (det : wins P (seen O R₀))
    (H : D.StepData he hn menu r O R₀ g goal frame P) :
    Nonempty (MRChecks.Records.Step (θ : Measure (Records l Γ Λ)) (tests _ _) p (goal q)
      (R₀.event q) (info (tests _ _) q K) (info (tests _ _) q ↑(insert frame.o K))) := by
  have force := MRChecks.Surface.force frame R₀ rfl lim H.mask.1 H.surface
  suffices hh : Nonempty (Evidence (tests _ _) (θ : Measure (Records l Γ Λ))
      R₀.event goal frame p) from
    ⟨build frame p generated R₀.reg target hh.some⟩
  apply D.evidence he hn menu r lim le frame length R₀.reg H.skip H.mask force
  intro u hd hs
  obtain ⟨m,C,W,grid,nz,hc,skip,mask,reads⟩ := H.grids u hd hs
  exact ⟨m,C,W,MRChecks.Observed.eligible grid,nz,hc,skip,mask,
    MRChecks.Observed.covered grid lim stable,
    D.represented he hn menu r eq reads (fun _ => MRChecks.Observed.included grid) det⟩

end Series.Family
end Sampling
end MRField

#print axioms MRField.Sampling.Series.Family.step
