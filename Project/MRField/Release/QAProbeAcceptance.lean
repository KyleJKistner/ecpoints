import MRField.Release.QAProbeReport

/-! The host grid can use the recorded span, together with any family
of face flags using the same old options. Its eligibility event is a
test on that mask, and winning isolation forces the old report. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace QAProbe.Record
open MRField.Arrays MRChecks.Tags MRChecks.Relabel MRChecks.Layout
open MRChecks.Observed MRChecks.Patterns MRChecks.Predicate MeasureTheory Filter
open scoped MeasureTheory Classical
variable {p l : ℕ} [Fact p.Prime] {Γ Λ : Type} {W : Plan p l Λ}
  {θ : ProbabilityMeasure (Records l Γ Λ)} {A : MRChecks.Tags.Action (tests _ _)
    (θ : Measure (Records l Γ Λ))}
  {q : Vertex (Fin l)} {B : Family (Fin l) (Records l Γ Λ)}
  {R : Cut A q B} {Z : Set (Records l Γ Λ)}
  {g : Filter ℕ} {ν : ℕ → ProbabilityMeasure (Records l Γ Λ)}

def flags (l : ℕ) (Γ Λ : Type) : MRChecks.Patterns.Record (Fin l) (Records l Γ Λ) Λ :=
  fun H x a ω => (ω (face H x a)).value

theorem flags_clopen (H : Finset (Fin l)) (v a : Vertex (Fin l)) (j : Λ) :
    IsClopen {ω : Records l Γ Λ | flags l Γ Λ H v a ω = j} :=
  (coordinate (face H v a) {y : Output Γ Λ | y.value = j}).1

variable (code : Question W ↪ ℕ) (u : Tags l)
  (G : Grid ν g (flags l Γ Λ) R Z W)

structure Fits : Prop where
  face_tags : ∀ j, used (face (G.dir j) (G.pt j) (G.anchor j)) ⊆ mask u
  reads : ∀ ω, G.joint (G.record ω) = joint (report code u ω)

variable {code u G}

theorem Fits.face_agree (fit : Fits code u G) (x y : Records l Γ Λ)
    (same : Agree (mask u) x y) : x ∈ faces G ↔ y ∈ faces G := by
  have eq (j : G.Face) : flags l Γ Λ (G.dir j) (G.pt j) (G.anchor j) x =
      flags l Γ Λ (G.dir j) (G.pt j) (G.anchor j) y :=
    congrArg Output.value (same _ (fit.face_tags j))
  simp only [faces,Set.mem_iInter,Set.mem_ofPred_eq,eq]

theorem Fits.test [Finite Λ] (fit : Fits code u G) : eligible G ∈ tests _ _ (mask u) := by
  refine ⟨closed G,fun x y same => and_congr (fit.face_agree x y same) ?_⟩
  change MRChecks.Joint.isolates _ (G.joint (G.record x)) ↔
    MRChecks.Joint.isolates _ (G.joint (G.record y))
  rw [fit.reads,fit.reads,report_agree code u same]

theorem Fits.accepted (fit : Fits code u G) (win : wins W (seen (flags l Γ Λ) R))
    {ω : Records l Γ Λ} (hω : ω ∈ eligible G) :
    ∃ V ∈ observed G, report code u ω = some V := by
  refine ⟨G.joint (G.record ω),⟨ω,hω,rfl⟩,?_⟩
  have nz := wins_ne_bot win _ hω.2
  rw [fit.reads] at nz ⊢
  cases e : report code u ω with
  | none => exact (nz (by rw [e];rfl)).elim
  | some V => rfl

end QAProbe.Record
#print axioms QAProbe.Record.flags_clopen
#print axioms QAProbe.Record.Fits.face_agree
#print axioms QAProbe.Record.Fits.test
#print axioms QAProbe.Record.Fits.accepted
