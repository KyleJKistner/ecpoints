import MRField.WindowRecords

/-! # Coverage of the two scored lattices for every proper set of directions -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10500
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m t d l cap colors q n r R : ℕ} [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {A : Type} {c : Atom (Arch.number k) (p^(m+1)) → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {V : SAV.AbVar k}


namespace Series.Window
open Arrays ChangeLattice QAInterp
attribute [local instance 5000] pieceAdd pieceModule
variable (W : Window s c (fun χ => atLayer V p t (m+1) χ ∧ Ambient.limited V p t (m+1) B R χ)
    (Change.obstacles V p t (m+1)) a b J ε p d (shadeCount V p q) l cap)
    (he : 0 < ε) (hn : 1 < p^(m+1))
    (menu : ℕ → Fin W.count → Menu L (p^(m+1))) (ht : t ≤ m)
    {I : Type} (P : I → Bool → QADuality.Piece V p t)
    (label : Character k → Option I) (value : Character k → Bool → SAV.GK k → QAInterp.Trace V p t)

local notation "X" => W.series he hn menu
local notation "G₀" => Fin W.count
local notation "Φ" => Ink V p m t W.count n R q I
local notation "L₀" => Alphabet P q r
local notation "π" => Coeff.pi p t

variable (marks : W.MarkChoices hn menu ht)
    (test : ∀ d₀, ℕ → List (Sigma ((W.series he hn menu).X d₀)) → Bool)
local notation "r₀" => W.combined he hn menu ht P label value marks test n r
open MRChecks.Scored Finset

theorem cover_at (a₀ : ℕ)
    (clean : ∀ v ∉ s.S, Ambient.Good V p v.resPrime)
    (rule : LabelRule P label value m)
    (prec : W.count ≤ n) (u : Φ) {w : I} (tag : u.2.1.1 = some w)
    (t₀ : Table W.count L₀)
    (boxes : ∀ H v, v ∈ t₀ H →
      ∃ Z, W.family.separated (half_pos (half_pos he)) hn menu a₀ Z ∧
        (X).Complete r₀ t₀ u H v a₀ Z)
    (o : Fin (shadeCount V p q)) (T : Set (Fin W.count))
    (proper : ∃ j, j ∉ T) :
    FinitePair.Data.Covered (fun g => (P w false).representation g)
      (fun g => (P w true).representation g) (modules P W.count q r w) t₀ o T := by
  have := (P w false).finite r
  have := (P w true).finite r
  obtain ⟨j,hj⟩ := proper
  let χ := W.signedField he hn menu a₀
  refine FinitePair.book_cover (M := (fun i => ↥(P i false).lattice)) (N := (fun i => ↥(P i true).lattice)) (l := r) w
    (readings P χ m B q false) (readings P χ m B q true)
    (W.localInk he hn menu ht P label value marks n a₀) (test a₀)
    (fun g => (P w false).representation g) (fun g => (P w true).representation g) t₀ o T ?_
  intro H sub v hv
  obtain ⟨Z,apart,h⟩ := boxes H v hv
  refine ⟨Z,h.top,h.lower,?_⟩
  have out : j ∉ H := fun hj' => hj (sub hj')
  have hprec : #(insert j H) ≤ n := (card_le_univ _).trans (by simpa using prec)
  have hh := h.label ∅ (empty_subset H)
  have tagged : label (χ (Sequence.node Z ∅)) = some w :=
    (congrArg (fun a => a.2.1.1) hh).trans tag
  have lim := (W.at_event he hn menu a₀ _ (h.keep ∅ (empty_subset H))).2.2.1
  have both (side : Bool) := fit_box (W.atPanel a₀) ht hn (menu a₀) P label value
    ⟨0,W.count_pos⟩ (W.basePoint he a₀) (marks a₀) Z H rule clean apart lim tagged
    (fun S hs => (h.label S hs).trans hh.symm) out hprec side (offset (P w) q o side) r
  exact ⟨both false,both true⟩

end Series.Window
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Window.cover_at
