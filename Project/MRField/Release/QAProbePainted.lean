import MRField.Release.QAProbeForce

/-! The limiting cut lies in a single vertex color. On finite
samples one can therefore require that color at every proper vertex
as well as the seen face flags. This is essential when the flag
itself records many shifts and does not select an inertia digit. -/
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

variable (ink : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ))
local notation "Ω" => Records l Γ Λ

def painted := MRChecks.Patch.test ink q fr.a (need fr)

theorem painted_closed (closed : ∀ v, IsClopen (ink v)) : IsClopen (painted fr ink) := by
  have eq : painted fr ink = ⋂ H : ↥(need fr), ink (MRChecks.Patch.corner q fr.a H.val) := by
    ext ω
    rw [Set.mem_iInter]
    exact ⟨fun h H => h H.val H.property,fun h H hH => h ⟨H,hH⟩⟩
  rw [eq]
  exact isClopen_iInter_of_finite fun _ => closed _

theorem painted_ae (sub : ∀ v, R.event v ≤ᵐ[(θ : Measure Ω)] ink v) :
    MRChecks.Patch.test R.event q fr.a (need fr) ≤ᵐ[(θ : Measure Ω)] painted fr ink := by
  have h : ∀ᵐ ω ∂(θ : Measure Ω), ∀ H : ↥(need fr),
      ω ∈ R.event (MRChecks.Patch.corner q fr.a H.val) →
      ω ∈ ink (MRChecks.Patch.corner q fr.a H.val) :=
    ae_all_iff.mpr fun H => sub _
  filter_upwards [h] with ω hω
  exact fun e H hH => hω ⟨H,hH⟩ (e H hH)

variable [Fintype Γ] [Fintype Λ] (le : g ≤ atTop)
    (lim : Tendsto ((D.rich he hn menu).law r) g (𝓝 θ))
    (closed : ∀ v, IsClopen (ink v))
    (sub : ∀ v, R.event v ≤ᵐ[(θ : Measure (Records l Γ Λ))] ink v)
include le lim closed sub

theorem painted_force (target : IsClopen (goal q)) (cl : IsClopen U)
    (sample : ∀ᶠ d in g, ∀ v, apart D he hn menu (pair fr) d v →
      observe D he hn menu r d v ∈ good fr →
      observe D he hn menu r d v ∈ painted fr ink →
      observe D he hn menu r d v ∈ goal q → observe D he hn menu r d v ∈ U) :
    MRChecks.Patch.test R.event q fr.a (need fr) ∩ goal q ≤ᵐ[(θ : Measure Ω)] U := by
  have clos : IsClopen (good fr) := MRChecks.Surface.closed fr R flags_clopen
  have inc := transfer D he hn menu r le lim (pair_injective fr)
    ((clos.inter (painted_closed fr ink closed)).inter target) cl
    (sample.mono fun _ h v ha hz => h v ha hz.1.1 hz.1.2 hz.2)
  filter_upwards [inc,MRChecks.Surface.admitted (O := flags l Γ Λ) fr R rfl,
    painted_ae fr ink sub] with _ h h' h''
  exact fun hx => h ⟨⟨h' hx.1,h'' hx.1⟩,hx.2⟩

theorem painted_step (stable : Fixed (flags l Γ Λ) R) (target : Regular A' ∅ goal)
    (cl : IsClopen (goal q)) (eq : W.J = I.erase fr.z) (length : 2 ≤ I.card)
    (win : wins W (seen (flags l Γ Λ) R)) (skip : (fr.o,q fr.o) ∉ S)
    (mask : U ∈ tests _ _ S)
    (sample : ∀ᶠ d in g, ∀ v, apart D he hn menu (pair fr) d v →
      observe D he hn menu r d v ∈ good fr →
      observe D he hn menu r d v ∈ painted fr ink →
      observe D he hn menu r d v ∈ goal q → observe D he hn menu r d v ∈ U)
    (grids : ∀ u, (∀ i, q i ≠ u i) → Disjoint (keep fr ∪ S) (tags u) →
      D.GridData he hn menu r (flags l Γ Λ) R g fr W U S u) :
    Nonempty (MRChecks.Records.Step (θ : Measure Ω) (tests _ _) p (goal q)
      (R.event q) (info (tests _ _) q I) (info (tests _ _) q ↑(insert fr.o I))) := by
  have forced := painted_force D he hn menu r fr ink le lim closed sub cl mask.1 sample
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
#print axioms QAProbe.Marked.painted_closed
#print axioms QAProbe.Marked.painted_ae
#print axioms QAProbe.Marked.painted_force
#print axioms QAProbe.Marked.painted_step
