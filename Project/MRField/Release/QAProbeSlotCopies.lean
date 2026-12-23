import MRField.Release.QAProbeSlotNames

/-! Use a single displaced vertex and retain all the other names of
the triple. This turns the finite test on tagged copies into the host
replacement diagrams on a positive report. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace QAProbe.Slot
open MRField.Arrays MRField.Phase QAProbe.Record
open MRChecks.Layout MRChecks.Relabel MRChecks.Tags MRChecks.ReadStep
open MRChecks.Predicate MRChecks.Patterns MRChecks.FiniteGrid MRChecks.Recenter
open Finset Filter MeasureTheory
open scoped Classical MeasureTheory Topology
variable {p l : ℕ} [Fact p.Prime] {Γ Λ : Type} {W : Plan p l Λ}
    {q : Vertex (Fin l)} {I : Finset (Fin l)}
    {θ : ProbabilityMeasure (Records l Γ Λ)}
    {A : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ Λ))}
    {E : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ)}
    {R : Cut A q E} (fr : Frame R.aux q I)
    {ν : ℕ → ProbabilityMeasure (Records l Γ Λ)} {g : Filter ℕ}
    (code : Question W ↪ ℕ)

abbrev moving (W : Plan p l Λ) (u : Vertex (Fin l)) (j : Slots l) :=
  MRChecks.Patch.corner (start W fr) (choose q u j) (support W j)

abbrev data (W : Plan p l Λ) (u : Vertex (Fin l)) :=
  oldTags W.J fr.z fr.o q fr.a u

variable (u : Vertex (Fin l)) (j : Slots l) (Z : Observation W)
local notation "L" => data fr W u
local notation "Y" => moving fr W u j
local notation "H" => support W j


theorem moving_free (hu : Disjoint (keep fr) (MRChecks.Predicate.tags u)) (i : Fin l) :
    (i, Y i) ∉ R.aux := by
  have c := clean W fr j hu
  rw [moving,MRChecks.Patch.corner]
  split
  next h => exact (c.2 i h).1
  exact c.1 i

def Values (ν : ℕ → ProbabilityMeasure (Records l Γ Λ)) (g : Filter ℕ) :=
  ∀ n : Names L Y → Tag (Fin l), directedNames L Y n → ∀ v a,
    Clean (R.aux ∪ named n) H v a →
    OnSamples ν g (MRChecks.Patch.all (test code L Y n Z) v a H ∩
      {ω | flags l Γ Λ H v a ω ∈ seen (flags l Γ Λ) R H}) (fun ω =>
      ∀ w ∈ values W j (flags l Γ Λ H v a ω), Nonempty (MRChecks.Replacement.Raw (tags q u) Z j w))

variable (eq : W.J = I.erase fr.z)
    (act : ∀ σ, Directions σ → ∀ x, A.act σ x = readAfter σ x)
    (hu : Disjoint (keep fr) (MRChecks.Predicate.tags u))
    [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W]

def atReport (ok : Values fr code u j Z ν g) :
    Copies ν g (flags l Γ Λ) R (tags q u) (support W) (values W) Z
      (event fr u ∩ {ω | read fr code u ω = some Z}) j where
  N := Names L Y
  y := Y
  free := moving_free fr u j hu
  u := initial L Y
  off := off L Y
  atGrid n := test code L Y n Z
  clopen n := test_clopen code L Y n Z
  equivariant := fun σ d _ n v => by
    rw [show (A.act σ : Records l Γ Λ → Records l Γ Λ) = readAfter σ from funext (act σ d)]
    exact test_move code L Y n Z v σ d
  here := by
    filter_upwards [at_face W fr eq act hu j H (Subset.refl _)] with ω h
    exact fun he => ⟨h he.1,(test_initial code L Y Z ω).mpr he.2⟩
  values := fun τ d _ => ok (τ ∘ initial L Y) (fun b => d _)

include eq act hu in
theorem diagrams (all : ∀ Z : Observation W, ∀ j, active W j → Values fr code u j Z ν g) :
    Diagrams fr code u ν g :=
  fun Z _ j hj => ⟨atReport fr code u j Z eq act hu (all Z j hj)⟩

end QAProbe.Slot
#print axioms QAProbe.Slot.moving_free
#print axioms QAProbe.Slot.atReport
#print axioms QAProbe.Slot.diagrams
