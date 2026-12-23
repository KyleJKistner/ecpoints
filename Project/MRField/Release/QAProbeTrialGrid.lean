import MRField.Release.QAProbeNarrowRule
import MRField.Release.QAProbePainted
import MRField.Release.QAProbeStep

/-! Assemble the old-grid and surface implications on the original
sampled family, keeping the same limiting law and the selected color. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6800
namespace QAProbe.Native
open MRField MRField.Sampling MRField.Phase MRField.Arrays QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells
open MRChecks.Layout MRChecks.Directions MRChecks.Tags MRChecks.Relabel
open Panel Record
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b ε : ℝ} {J : ℕ} {A : SAV.AbVar k}
  {E : Character k → Prop} {T : Series s c E a b J ε}
  {Γ Λ : Type} {W : Plan p l Λ}
  (D : T.Family l) (rise : ∀ χ, E χ → atLayer A p t (m+1) χ)

namespace Trial
variable {D rise} (P : Trial D rise W)
    (he : 0 < ε) (hn : 1 < p^(m+1)) (M : ℕ → Fin l → Catalogue K)
    (code : Question W ↪ ℕ) (r : (D.rich he hn (menus D M)).Program Γ Λ)
    [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W] [Finite Λ]
open MRChecks.ReadStep MRChecks.Patterns MRChecks.Predicate MeasureTheory
open scoped MeasureTheory Topology
variable {q u : Vertex (Fin l)} {I : Finset (Fin l)}
  {g : Filter ℕ} {θ : ProbabilityMeasure (Records l Γ Λ)}
  {A' : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ Λ))}
  {base goal : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ)}
  {R : Cut A' q base} (fr : Frame R.aux q I)

abbrev grids (W : Plan p l Λ) (u : Vertex (Fin l)) :=
  MRChecks.Observed.Grid ((D.rich he hn (menus D M)).law r) g
    (flags l Γ Λ) R
    (⋂ H, moved q u (I.erase fr.z) H ⁻¹' MRChecks.Patch.test R.event q fr.a (old fr)) W

variable (hr : P.installed he hn M code r)
  (hz : P.z = fr.z) (ho : P.o = fr.o) (eq : W.J = I.erase fr.z)
  (win : wins W (MRChecks.Patterns.seen (flags l Γ Λ) R))

include hr hz eq win
theorem grid (hu : ∀ i, fr.a i ≠ u i)
    {G : grids (D := D) (g := g) he hn M r fr W u}
    (fit : QAProbe.Record.Fits code (P.gridTags q fr.a u) G) :
    D.GridData he hn (menus D M) r (flags l Γ Λ) R g fr W
      (phase code (P.queries q fr.a) 0) (mask (P.queries q fr.a)) u := by
  have old_rule := P.rule he hn M code r q fr.a u hr fr.diff hu
    (Y := MRChecks.Observed.eligible G) (Ω := MRChecks.Observed.observed G)
    (fun _ h => fit.accepted win h)
  have skip : (fr.z,q fr.z) ∉ mask (P.gridTags q fr.a u) := by
    rw [← hz]
    exact misses_z _ _ _ _ _ _ P.out (fr.diff P.z)
  have fresh : (fr.z,q fr.z) ∈ mask (P.queries q fr.a) := by
    rw [← hz]; exact fresh_mem _ _ _ _ _
  have anc : (fr.z,fr.a fr.z) ∈ mask (P.queries q fr.a) := by
    rw [← hz]; exact anchor_mem _ _ _ _ _
  rw [hz] at old_rule
  exact gridData D he hn M r fr eq G skip fit.test fresh anc old_rule

variable [Fintype Γ] [Fintype Λ] [g.NeBot]
    (ink : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ))
local notation "ω" => Marked.observe D he hn (menus D M) r
include ho
theorem step (le : g ≤ atTop)
    (lim : Tendsto ((D.rich he hn (menus D M)).law r) g (𝓝 θ))
    (closed : ∀ v, IsClopen (ink v))
    (sub : ∀ v, R.event v ≤ᵐ[(θ : Measure (Records l Γ Λ))] ink v)
    (stable : Fixed (flags l Γ Λ) R) (target : Regular A' ∅ goal)
    (cl : IsClopen (goal q)) (length : 2 ≤ I.card)
    (sample : ∀ᶠ d in g, ∀ v, Marked.apart D he hn (menus D M) (Marked.pair fr) d v →
      ω d v ∈ Marked.good fr → ω d v ∈ Marked.painted fr ink →
      ω d v ∈ goal q → ω d v ∈ phase code (P.queries q fr.a) 0)
    (old : ∀ u, (∀ i, q i ≠ u i) → Disjoint (keep fr ∪ mask (P.queries q fr.a)) (tags u) →
      ∃ G : grids (D := D) (g := g) he hn M r fr W u,
        QAProbe.Record.Fits code (P.gridTags q fr.a u) G) :
    Nonempty (MRChecks.Records.Step (θ : Measure (Records l Γ Λ)) (tests _ _) p (goal q)
      (R.event q) (info (tests _ _) q I) (info (tests _ _) q ↑(insert fr.o I))) := by
  have skip : (fr.o,q fr.o) ∉ mask (P.queries q fr.a) := by
    rw [← ho]
    exact misses_o _ _ _ _ _ P.extra_out P.diff (fr.diff P.o)
  refine Marked.painted_step D he hn (menus D M) r fr ink le lim closed sub stable target cl eq
    length win skip (phase_test _ _ _) sample ?_
  intro u ne dis
  obtain ⟨G,fit⟩ := old u ne dis
  exact P.grid he hn M code r fr hr hz eq win (spare fr dis) fit

end Trial
end QAProbe.Native
#print axioms QAProbe.Native.Trial.grid
#print axioms QAProbe.Native.Trial.step
