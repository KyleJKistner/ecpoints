import MRField.ArchiveGrid
import MRField.Release.QAProbeSlotKnown
import MRField.Release.QAProbeSlotPatch

/-! # An old grid from pointwise checks on the same trimmed experiment -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8150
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


open MRChecks.FiniteGrid
open scoped Topology
variable [Fintype Γ] [Fintype Λ] (le : g ≤ atTop)
local notation "menu₀" => menus D M
local notation "obs" => Marked.observe D he hn (menus D M) r
local notation "fld" => flags l Γ Λ

def ProjectedAt (u : Vertex (Fin l)) : Prop :=
  ∀ (d : ℕ) (v : Marked.Draws D he hn menu₀ d) (Z : Observation W),
    Slot.read fr code u (obs d v) = some Z → ∀ j, ∀ y ∈ Z,
      y j ∈ Submodule.span (ZMod p) (MRChecks.Layout.values W j
        (fld (MRChecks.Layout.support W j) (Slot.start W fr) (Slot.choose q u j) (obs d v)))

def ReplacedAt (u : Vertex (Fin l)) : Prop :=
  ∀ d (x : Marked.Draws D he hn menu₀ d) (Z : Observation W) (j : Slots l), active W j →
    ∀ (names : Slot.Names (Slot.data fr W u) (Slot.moving fr W u j) → Tag (Fin l))
      (v a : Vertex (Fin l)),
      obs d x ∈ MRChecks.Patch.all
        (Slot.test code (Slot.data fr W u) (Slot.moving fr W u j) names Z)
          v a (MRChecks.Layout.support W j) →
      ∀ y ∈ MRChecks.Layout.values W j (fld (MRChecks.Layout.support W j) v a (obs d x)),
        Nonempty (MRChecks.Replacement.Raw (Slot.tags q u) Z j y)

include le in
theorem projects_of_points (hproj : D.ProjectedAt he hn M code r fr u) :
    Slot.Projects fr code u ((D.rich he hn (menus D M)).law r) g := by
  intro j Z
  refine Marked.onSamples D he hn menu₀ r le (Marked.pair_injective fr)
    (report_clopen code _ (some Z)).isOpen.measurableSet _ ?_ ?_
  · exact (MRChecks.Surface.clopen_flag _ (flags_clopen (Γ := Γ) (Λ := Λ) (MRChecks.Layout.support W j)
      (Slot.start W fr) (Slot.choose q u j))
      {z | ∀ y ∈ Z, y j ∈ Submodule.span (ZMod p) (MRChecks.Layout.values W j z)}).isOpen.measurableSet
  exact Eventually.of_forall fun d v _ h => hproj d v Z h j

include le in
theorem copies_of_points (hrep : D.ReplacedAt he hn M code r fr u)
    (Z : Observation W) (j : Slots l) (ha : active W j) :
    Slot.Values fr code u j Z ((D.rich he hn (menus D M)).law r) g := by
  intro nm _ v a _
  have cl := closed_faces _ v a (MRChecks.Layout.support W j)
    (Slot.test_clopen (Γ := Γ) code (Slot.data fr W u) (Slot.moving fr W u j) nm Z)
  have sel := MRChecks.Surface.clopen_flag _ (flags_clopen (Γ := Γ) (Λ := Λ) (MRChecks.Layout.support W j) v a)
    (MRChecks.Patterns.seen (flags l Γ Λ) R (MRChecks.Layout.support W j))
  refine Marked.onSamples D he hn menu₀ r le (Marked.pair_injective fr)
    (cl.inter sel).isOpen.measurableSet _ ?_ ?_
  · exact (MRChecks.Surface.clopen_flag _ (flags_clopen (Γ := Γ) (Λ := Λ) (MRChecks.Layout.support W j) v a)
      {z | ∀ y ∈ MRChecks.Layout.values W j z,
        Nonempty (MRChecks.Replacement.Raw (Slot.tags q u) Z j y)}).isOpen.measurableSet
  exact Eventually.of_forall fun d x _ h => hrep d x Z j ha nm v a h.1

variable [g.NeBot] (lim : Tendsto ((D.rich he hn (menus D M)).law r) g (𝓝 θ))

include le lim in
theorem grid_of_points (eq : W.J = I.erase fr.z)
    (act : ∀ σ, Directions σ → ∀ x, A'.act σ x = readAfter σ x)
    (hu : Disjoint (keep fr) (MRChecks.Predicate.tags u)) (ne : ∀ i, q i ≠ u i)
    (hproj : D.ProjectedAt he hn M code r fr u)
    (hrep : D.ReplacedAt he hn M code r fr u)
    (indices : Fin l → Fin 3 → ℕ) (inj : ∀ j, Function.Injective (indices j))
    (present : ∀ᶠ d in g, ∀ x, Marked.apart D he hn menu₀ indices d x →
      obs d x ∈ Slot.known W fr u → Slot.read fr code u (obs d x) ≠ none) :
    ∃ G : D.copiesAt (W := W) (g := g) he hn M r fr u,
      Fits code (oldTags W.J fr.z fr.o q fr.a u) G := by
  have cl : IsClopen {ω : Records l Γ Λ | Slot.read fr code u ω ≠ none} :=
    (report_clopen (Γ := Γ) code (Slot.data fr W u) none).compl
  have tr : Slot.known W fr u ≤ᵐ[(θ : Measure (Records l Γ Λ))]
      {ω | Slot.read fr code u ω ≠ none} :=
    Marked.transfer D he hn menu₀ r le lim inj (Slot.known_closed W fr u) cl present
  have yes : Slot.Present fr code u := (Slot.known_ae W fr eq act hu).trans tr
  have h₁ := D.projects_of_points he hn M code r fr le hproj
  have h₂ : Slot.Diagrams fr code u ((D.rich he hn (menus D M)).law r) g := Slot.diagrams fr code u eq act hu (D.copies_of_points he hn M code r fr le hrep)
  exact ⟨Slot.grid fr code eq act hu ne yes h₁ h₂,Slot.fits fr code eq act hu ne yes h₁ h₂⟩

end Series.Family
end MRField.Sampling
#print axioms MRField.Sampling.Series.Family.grid_of_points
