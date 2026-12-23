import MRField.SlotSamples

/-! # Keep the paint and the trimming event on every old vertex and every proper sample vertex -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace QAProbe.Slot
open MRField.Arrays MRField.Phase QAProbe.Record
open MRChecks.Layout MRChecks.Relabel MRChecks.Tags MRChecks.ReadStep
open MRChecks.Predicate MRChecks.Patterns Finset Filter MeasureTheory
open scoped Classical MeasureTheory
variable {p l : ℕ} [Fact p.Prime] {Γ Λ : Type} (W : Plan p l Λ)
    {q u : Vertex (Fin l)} {I : Finset (Fin l)}
    {θ : ProbabilityMeasure (Records l Γ Λ)}
    {A : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ Λ))}
    {E : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ)}
    {R : Cut A q E} (fr : Frame R.aux q I)
    (eq : W.J = I.erase fr.z)
    (act : ∀ σ, Directions σ → ∀ x, A.act σ x = readAfter σ x)
    (hu : Disjoint (keep fr) (MRChecks.Predicate.tags u))

variable (B H : Finset (Fin l)) (subB : B ⊆ W.J)
    (subH : H ⊆ insert fr.o W.J)


variable (C : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ))
    (cl : ∀ x, IsClopen (C x)) (sub : ∀ x, R.event x ≤ᵐ[(θ : Measure (Records l Γ Λ))] C x)

def tinted (u : Vertex (Fin l)) : Set (Records l Γ Λ) :=
  ⋂ B : ↥W.J.powerset, ⋂ H : ↥(insert fr.o W.J).powerset,
    C (MRChecks.Patch.corner (start W fr) (second q u B.val) H.val)

def border : Set (Records l Γ Λ) :=
  ⋂ H : ↥(need fr), C (MRChecks.Patch.corner q fr.a H.val)

include cl in
theorem tinted_closed (u : Vertex (Fin l)) : IsClopen (tinted W fr C u) :=
  isClopen_iInter_of_finite fun _ => isClopen_iInter_of_finite fun _ => cl _

include cl in
theorem border_closed : IsClopen (border fr C) := isClopen_iInter_of_finite fun _ => cl _

theorem tinted_at {ω : Records l Γ Λ} (h : ω ∈ tinted W fr C u)
    (hB : B ⊆ W.J) (hH : H ⊆ insert fr.o W.J) :
    ω ∈ C (MRChecks.Patch.corner (start W fr) (second q u B) H) :=
  Set.mem_iInter.mp (Set.mem_iInter.mp h ⟨B,mem_powerset.mpr hB⟩) ⟨H,mem_powerset.mpr hH⟩

theorem border_at {ω : Records l Γ Λ} (h : ω ∈ border fr C) (hH : H ∈ need fr) :
    ω ∈ C (MRChecks.Patch.corner q fr.a H) := Set.mem_iInter.mp h ⟨H,hH⟩

include eq act hu sub in
theorem tinted_ae : event fr u ≤ᵐ[(θ : Measure (Records l Γ Λ))] tinted W fr C u := by
  have ok : ∀ᵐ ω ∂(θ : Measure (Records l Γ Λ)), ∀ B : ↥W.J.powerset,
      ∀ H : ↥(insert fr.o W.J).powerset, ω ∈ event fr u →
        ω ∈ C (MRChecks.Patch.corner (start W fr) (second q u B.val) H.val) :=
    ae_all_iff.mpr fun b => ae_all_iff.mpr fun h =>
      (enlarged_point W fr eq act hu _ _ (mem_powerset.mp b.prop) (mem_powerset.mp h.prop)).trans (sub _)
  filter_upwards [ok] with ω h
  exact fun hx => Set.mem_iInter.mpr fun b => Set.mem_iInter.mpr fun i => h b i hx

include sub in
theorem border_ae :
    MRChecks.Patch.test R.event q fr.a (need fr) ≤ᵐ[(θ : Measure (Records l Γ Λ))] border fr C := by
  have ok : ∀ᵐ ω ∂(θ : Measure (Records l Γ Λ)), ∀ H : ↥(need fr),
      ω ∈ R.event (MRChecks.Patch.corner q fr.a H.val) →
      ω ∈ C (MRChecks.Patch.corner q fr.a H.val) := ae_all_iff.mpr fun _ => sub _
  filter_upwards [ok] with ω h
  exact fun hx => Set.mem_iInter.mpr fun i => h i (hx _ i.prop)

end QAProbe.Slot
#print axioms QAProbe.Slot.tinted_ae
#print axioms QAProbe.Slot.border_ae
