import MRField.Release.QAProbeTransfer
import MRField.Release.QAProbeAcceptance
import MRField.MarkedGrid

/-! Transfer the arithmetic equality at a separated marked sample to
the host limit, using the actual flags of all required faces. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6600
namespace QAProbe.Marked
open MRField MRField.Sampling MRField.Arrays
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter MeasureTheory
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells
open scoped Topology MeasureTheory Classical

variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {n : ℕ} [NeZero n] {s : Setup h n} {A : Type} {c : Atom (Arch.number k) n → A}
  {a b ε : ℝ} {J l M : ℕ} {E : Character k → Prop}
  {T : Series s c E a b J ε} (D : T.Family l) (he : 0 < ε) (hn : 1 < n)
  (menu : ℕ → Fin l → Menu L n) {Γ Λ : Type}
  (r : (D.rich he hn menu).Program Γ Λ)
  {g : Filter ℕ} [g.NeBot] {θ : ProbabilityMeasure (Records l Γ Λ)}
  {q : MRChecks.Tags.Vertex (Fin l)} {I : Finset (Fin l)}
  {A' : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ Λ))}
  {base : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ)}
  {R : MRChecks.Patterns.Cut A' q base}

open MRChecks.ReadStep MRChecks.Patterns MRChecks.Relabel MRChecks.Tags
open MRChecks.Predicate MRChecks.Layout MRChecks.Patch
open QAProbe.Record

variable (fr : Frame R.aux q I) {p : ℕ} [Fact p.Prime]
  {goal : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ)}
  {W : Plan p l Λ} {U : Set (Records l Γ Λ)} {S : Finset (Tag (Fin l))}

def pair (j : Fin l) : Fin 2 → ℕ := ![fr.a j,q j]

theorem pair_injective (j : Fin l) : Function.Injective (pair fr j) := by
  intro i k e
  fin_cases i <;> fin_cases k
  · rfl
  · exact (fr.diff _ e.symm).elim
  · exact (fr.diff _ e).elim
  · rfl

abbrev good := MRChecks.Surface.admissible fr R (flags l Γ Λ)

variable [Fintype Γ] [Fintype Λ] (le : g ≤ atTop)
    (lim : Tendsto ((D.rich he hn menu).law r) g (𝓝 θ))
include le lim

theorem force (target : IsClopen (goal q)) (cl : IsClopen U)
    (test : ∀ᶠ d in g, ∀ v, apart D he hn menu (pair fr) d v →
      observe D he hn menu r d v ∈ good fr →
      observe D he hn menu r d v ∈ goal q → observe D he hn menu r d v ∈ U) :
    MRChecks.Patch.test R.event q fr.a (need fr) ∩ goal q ≤ᵐ[(θ : Measure (Records l Γ Λ))] U := by
  have clos : IsClopen (good fr) := MRChecks.Surface.closed fr R flags_clopen
  have inc := transfer D he hn menu r le lim (pair_injective fr) (clos.inter target) cl
    (test.mono fun _ h v ha hz => h v ha hz.1 hz.2)
  filter_upwards [inc, MRChecks.Surface.admitted (O := flags l Γ Λ) fr R rfl] with _ h h'
  exact fun hx => h ⟨h' hx.1,hx.2⟩

theorem step (stable : Fixed (flags l Γ Λ) R) (target : Regular A' ∅ goal)
    (cl : IsClopen (goal q)) (eq : W.J = I.erase fr.z) (length : 2 ≤ I.card)
    (win : wins W (seen (flags l Γ Λ) R)) (skip : (fr.o,q fr.o) ∉ S)
    (mask : U ∈ tests _ _ S)
    (sample : ∀ᶠ d in g, ∀ v, apart D he hn menu (pair fr) d v →
      observe D he hn menu r d v ∈ good fr →
      observe D he hn menu r d v ∈ goal q → observe D he hn menu r d v ∈ U)
    (grids : ∀ u, (∀ i, q i ≠ u i) → Disjoint (keep fr ∪ S) (tags u) →
      D.GridData he hn menu r (flags l Γ Λ) R g fr W U S u) :
    Nonempty (MRChecks.Records.Step (θ : Measure (Records l Γ Λ)) (tests _ _) p (goal q)
      (R.event q) (info (tests _ _) q I) (info (tests _ _) q ↑(insert fr.o I))) := by
  have forced := force D he hn menu r fr le lim cl mask.1 sample
  suffices hh : Nonempty (Evidence (tests _ _) (θ : Measure (Records l Γ Λ))
      R.event goal fr p) from
    ⟨build fr p generated R.reg target hh.some⟩
  apply D.evidence he hn menu r lim le fr length R.reg skip mask forced
  intro u hd hs
  obtain ⟨m,C,V,G,nz,hc,fresh,old,reads⟩ := grids u hd hs
  exact ⟨m,C,V,MRChecks.Observed.eligible G,nz,hc,fresh,old,
    MRChecks.Observed.covered G lim stable,
    D.represented he hn menu r eq reads (fun _ => MRChecks.Observed.included G) win⟩

end QAProbe.Marked
#print axioms QAProbe.Marked.pair_injective
#print axioms QAProbe.Marked.force
#print axioms QAProbe.Marked.step
