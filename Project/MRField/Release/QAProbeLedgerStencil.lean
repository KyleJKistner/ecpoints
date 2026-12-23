import MRField.Release.QAProbeLedgerInk

/-! The binary event supplies two ordinary families of constant
stain, one on the shifted proper faces and one with z held fixed
on the enlarged box. The missing full corner is never requested. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 690000
namespace QAProbe.Ledger.Ink
open MRField MRField.Arrays MRField.Phase MRField.Sampling QAProbe.Record
open MRChecks.Layout MRChecks.Relabel MRChecks.Tags MRChecks.ReadStep
open MRChecks.Predicate MRChecks.Patterns Finset MeasureTheory
open scoped Classical MeasureTheory

variable {l colors p : ℕ} {Γ Λ : Type} [Fintype Γ] [Fintype Λ] [Fact p.Prime]
    {X : Fin l → Type} (m₀ : Marking X Γ Λ) (event : (∀ i, X i) → Prop)
    (draws : Options X) (palette : Γ → Fin l → Fin colors) (ink : Γ)
    {q u : Vertex (Fin l)} {I : Finset (Fin l)}
    {θ : ProbabilityMeasure (Records l Γ Λ)}
    {A : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ Λ))}
    {E : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ)}
    {R : Cut A q E} (fr : Frame R.aux q I)

local notation "color" => MRChecks.ArrayLaw.Shape.code (description (L := Λ) palette) ink
local notation "ω" => Rules.record (Marking.rules m₀ event) draws


local notation "Y" => grid₂ draws fr
local notation "b₀" => SampleFace.first I
local notation "c₀" => SampleFace.first (insert fr.o I)
local notation "b₁" => SampleFace.last (l := l)
local notation "z₀" => fun i => Y i (b₀ i)
local notation "x₀" => fun i => Y i (c₀ i)
local notation "H₀" => insert fr.o (I.erase fr.z)

variable (ok : Rules.record (Marking.rules m₀ event) draws ∈
    Marked.painted fr (MRChecks.ArrayLaw.Shape.code (description (L := Λ) palette) ink))
include ok

theorem binary_low (K : Finset (Fin l)) (sub : I ⊆ K) (le : K ⊆ insert fr.o I) :
    let x := fun i => Y i (SampleFace.first K i)
    event x ∧ m₀.paint x = ink := by
  have h := binary m₀ event draws palette ink fr ok K ∅ sub le ⟨_,fr.hz,notMem_empty _⟩
  simpa only [QAInterp.vertex,notMem_empty,ite_false] using h

theorem shifted :
    (event z₀ ∧ m₀.paint z₀ = ink) ∧
    ∀ S ⊂ I, m₀.paint (fun i => Y i (QAInterp.vertex b₀ b₁ S i)) = m₀.paint z₀ := by
  have h := binary_low m₀ event draws palette ink fr ok I (Subset.refl _) (subset_insert _ _)
  refine ⟨h,fun S hs => ?_⟩
  have miss : ∃ i ∈ I, i ∉ S := by
    by_contra! h
    exact hs.2 h
  exact (binary m₀ event draws palette ink fr ok I S (Subset.refl _) (subset_insert _ _)
    miss).2.trans h.2.symm

theorem held :
    (event x₀ ∧ m₀.paint x₀ = ink) ∧
    ∀ S ⊆ H₀, m₀.paint (fun i => Y i (QAInterp.vertex c₀ b₁ S i)) = m₀.paint x₀ := by
  have h := binary_low m₀ event draws palette ink fr ok (insert fr.o I)
    (subset_insert _ _) (Subset.refl _)
  refine ⟨h,fun S hs => ?_⟩
  have ne : fr.z ≠ fr.o := fun e => fr.ho (e ▸ fr.hz)
  have miss : ∃ i ∈ I, i ∉ S := ⟨_,fr.hz,fun he =>
    (show fr.z ∉ H₀ by simp [ne]) (hs he)⟩
  exact (binary m₀ event draws palette ink fr ok (insert fr.o I) S
    (subset_insert _ _) (Subset.refl _) miss).2.trans h.2.symm

end QAProbe.Ledger.Ink
#print axioms QAProbe.Ledger.Ink.binary_low
#print axioms QAProbe.Ledger.Ink.shifted
#print axioms QAProbe.Ledger.Ink.held
