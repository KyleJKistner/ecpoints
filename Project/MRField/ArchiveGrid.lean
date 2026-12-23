import MRField.MissingChecks
import MRField.Release.QAProbeTags
import MRField.Release.QAProbeApplication

/-! # Old observations on the trimmed experiment itself -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6800
namespace MRField.Sampling
open QAProbe
open MRField MRField.Sampling MRField.Phase MRField.Arrays
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells
open MRChecks.Layout MRChecks.Directions MRChecks.Tags MRChecks.Relabel
open QAProbe.Record
open scoped Classical

namespace Series.Family
variable {k : Type} [Field k] [NumberField k] {p n l : ℕ} [NeZero n]
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h n}
  {C : Type} {c : Atom (Arch.number k) n → C}
  {a b ε : ℝ} {J : ℕ} {E : Character k → Prop}
  {T : Series s c E a b J ε}
  {Γ Λ : Type} {W : Plan p l Λ}
  (D : T.Family l) (he : 0 < ε) (hn : 1 < n) (M : ℕ → Fin l → Catalogue K)
  (code : Question W ↪ ℕ) (r : (D.rich he hn (menus D M)).Program Γ Λ)

  [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W] [Finite Λ]

open MRChecks.ReadStep MRChecks.Patterns MRChecks.Predicate MeasureTheory
open scoped MeasureTheory
variable {q u : Vertex (Fin l)} {I : Finset (Fin l)}
  {g : Filter ℕ} {θ : ProbabilityMeasure (Records l Γ Λ)}
  {A' : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ Λ))}
  {base goal : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ)}
  {R : Cut A' q base} (fr : Frame R.aux q I)

abbrev copiesAt (u : Vertex (Fin l)) :=
  MRChecks.Observed.Grid ((D.rich he hn (menus D M)).law r) g
    (flags l Γ Λ) R
    (⋂ H, moved q u (I.erase fr.z) H ⁻¹' MRChecks.Patch.test R.event q fr.a (old fr)) W


local notation "U" => phaseTags W.J fr.z fr.o q fr.a

def reportsAt (z o : Fin l) : Prop :=
  ∃ batches : ∀ d, Batch (D.panels d) W 3,
  ∀ (q a u : Vertex (Fin l)), (∀ i, q i ≠ a i) → (∀ i, a i ≠ u i) →
    ∀ (Y : Set (Records l Γ Λ)) (Ω : Set (Observation W)),
      (∀ ω ∈ Y, ∃ v ∈ Ω, report code (oldTags W.J z o q a u) ω = some v) →
      oldRule D he hn M r batches q u z (a z) (mask (phaseTags W.J z o q a))
        (phase code (phaseTags W.J z o q a) 0) Y Ω

theorem from_report
    (installed : D.reportsAt he hn M code r fr.z fr.o)
    (eq : W.J = I.erase fr.z)
    (win : wins W (MRChecks.Patterns.seen (flags l Γ Λ) R))
    (fresh : Disjoint (keep fr ∪ mask U) (tags u))
    {G : D.copiesAt (W := W) (g := g) he hn M r fr u}
    (fit : Fits code (oldTags W.J fr.z fr.o q fr.a u) G) :
    D.GridData he hn (menus D M) r (flags l Γ Λ) R g fr W
      (phase code U 0) (mask U) u := by
  obtain ⟨batches,rule⟩ := installed
  have hz : fr.z ∉ W.J := by rw [eq]; exact notMem_erase _ _
  have h₁ := rule q fr.a u fr.diff (spare fr fresh)
    (MRChecks.Observed.eligible G) (MRChecks.Observed.observed G) (fun _ h => fit.accepted win h)
  exact QAProbe.gridData D he hn M r fr eq G (misses_z _ _ _ _ _ _ hz (fr.diff fr.z))
    fit.test (fresh_mem _ _ _ _ _) (anchor_mem _ _ _ _ _) h₁

end Series.Family
end MRField.Sampling
#print axioms MRField.Sampling.Series.Family.from_report
