import MRField.KeepPaint

/-! # Keep every selected paint while testing simultaneous old readings -/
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

variable [g.NeBot] (lim : Tendsto ((D.rich he hn (menus D M)).law r) g (𝓝 θ))

variable (C₀ : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ))
    (closed : ∀ x, IsClopen (C₀ x))
    (sub : ∀ x, R.event x ≤ᵐ[(θ : Measure (Records l Γ Λ))] C₀ x)
include le lim closed sub in
theorem grid_of_paints (eq : W.J = I.erase fr.z)
    (act : ∀ σ, Directions σ → ∀ x, A'.act σ x = readAfter σ x)
    (hu : Disjoint (keep fr) (MRChecks.Predicate.tags u)) (ne : ∀ i, q i ≠ u i)
    (hproj : D.ProjectedAt he hn M code r fr u)
    (hrep : D.ReplacedAt he hn M code r fr u)
    (indices : Fin l → Fin 3 → ℕ) (inj : ∀ j, Function.Injective (indices j))
    (present : ∀ᶠ d in g, ∀ x, Marked.apart D he hn menu₀ indices d x →
      obs d x ∈ Slot.known W fr u → obs d x ∈ Slot.tinted W fr C₀ u → Slot.read fr code u (obs d x) ≠ none) :
    ∃ G : D.copiesAt (W := W) (g := g) he hn M r fr u,
      Fits code (oldTags W.J fr.z fr.o q fr.a u) G := by
  have cl : IsClopen {ω : Records l Γ Λ | Slot.read fr code u ω ≠ none} :=
    (report_clopen (Γ := Γ) code (Slot.data fr W u) none).compl
  have tr : Slot.known W fr u ∩ Slot.tinted W fr C₀ u ≤ᵐ[(θ : Measure (Records l Γ Λ))]
      {ω | Slot.read fr code u ω ≠ none} :=
    Marked.transfer D he hn menu₀ r le lim inj ((Slot.known_closed W fr u).inter
      (Slot.tinted_closed W fr C₀ closed u)) cl (present.mono fun _ h v ha h₀ => h v ha h₀.1 h₀.2)
  have yes : Slot.Present fr code u := by
    filter_upwards [tr,Slot.known_ae W fr eq act hu,Slot.tinted_ae W fr eq act hu C₀ sub] with ω z h h'
    exact fun he => z ⟨h he,h' he⟩
  have h₁ := D.projects_of_points he hn M code r fr le hproj
  have h₂ := Slot.diagrams fr code u eq act hu (D.copies_of_points he hn M code r fr le hrep)
  exact ⟨Slot.grid fr code eq act hu ne yes h₁ h₂,Slot.fits fr code eq act hu ne yes h₁ h₂⟩

end Series.Family
end MRField.Sampling
#print axioms MRField.Sampling.Series.Family.grid_of_paints
