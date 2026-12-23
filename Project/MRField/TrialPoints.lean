import MRField.Release.QAProbeTrialGrid
import MRField.PaintGrid

/-! # The installed arithmetic trials give a step once both finite comparisons are checked -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 9900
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

variable (hr : P.installed he hn M code r)
  (hz : P.z = fr.z) (ho : P.o = fr.o) (eq : W.J = I.erase fr.z)
  (win : wins W (MRChecks.Patterns.seen (flags l Γ Λ) R))

include hr hz eq win
variable [Fintype Γ] [Fintype Λ] [g.NeBot]
    (ink : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ))
local notation "ω" => Marked.observe D he hn (menus D M) r
include ho
local notation "inds" => fun (u : Vertex (Fin l)) (j : Fin l) => ![fr.a j,q j,u j]
theorem step_of_checks (le : g ≤ atTop)
    (lim : Tendsto ((D.rich he hn (menus D M)).law r) g (𝓝 θ))
    (closed : ∀ v, IsClopen (ink v))
    (sub : ∀ v, R.event v ≤ᵐ[(θ : Measure (Records l Γ Λ))] ink v)
    (stable : Fixed (flags l Γ Λ) R) (target : Regular A' ∅ goal)
    (cl : IsClopen (goal q)) (length : 2 ≤ I.card)
    (sample : ∀ᶠ d in g, ∀ v, Marked.apart D he hn (menus D M) (Marked.pair fr) d v →
      ω d v ∈ Marked.good fr → ω d v ∈ Marked.painted fr ink →
      ω d v ∈ goal q → ω d v ∈ phase code (P.queries q fr.a) 0)
    (action : ∀ σ, Directions σ → ∀ x, A'.act σ x = readAfter σ x)
    (proj : ∀ u, D.ProjectedAt he hn M code r fr u)
    (rep : ∀ u, Disjoint (keep fr) (MRChecks.Predicate.tags u) → D.ReplacedAt he hn M code r fr u)
    (old : ∀ u, (∀ i, q i ≠ u i) → Disjoint (keep fr) (MRChecks.Predicate.tags u) →
      ∀ᶠ d in g, ∀ x, Marked.apart D he hn (menus D M) (inds u) d x →
        ω d x ∈ Slot.known W fr u → ω d x ∈ Slot.tinted W fr ink u →
        Slot.read fr code u (ω d x) ≠ none) :
    Nonempty (MRChecks.Records.Step (θ : Measure (Records l Γ Λ)) (tests _ _) p (goal q)
      (R.event q) (info (tests _ _) q I) (info (tests _ _) q ↑(insert fr.o I))) := by
  refine P.step he hn M code r fr hr hz ho eq win ink le lim closed sub stable target cl length sample ?_
  intro u ne hs
  have hu := Disjoint.mono_left Finset.subset_union_left hs
  have distinct (j : Fin l) : Function.Injective (inds u j) := by
    have a := fr.diff j
    have b := spare fr hs j
    have c := ne j
    intro i i' h
    fin_cases i <;> fin_cases i'
    · rfl
    · exact (a h.symm).elim
    · exact (b h).elim
    · exact (a h).elim
    · rfl
    · exact (c h).elim
    · exact (b h.symm).elim
    · exact (c h.symm).elim
    rfl
  obtain ⟨G,ok⟩ := D.grid_of_paints he hn M code r fr le lim ink closed sub eq action hu ne
    (proj u) (rep u hu) (inds u) distinct (old u ne hu)
  refine ⟨G,?_⟩
  unfold gridTags
  rw [hz,ho]
  exact ok

end Trial
end QAProbe.Native
#print axioms QAProbe.Native.Trial.step_of_checks
