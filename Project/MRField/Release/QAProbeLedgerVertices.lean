import MRField.Release.QAProbeSampleMatrix
import MRField.Release.QAProbeNativeVertices

/-! Identify the unmarked base and the switched base with the
two lower corners of the sampled matrix for any installed design. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6200
namespace QAProbe.SampleFace
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Γ Λ : Type} {W : Plan p l Λ}

open Panel

open MRChecks.Relabel QAProbe.Native
open MRField.Arrays QAProbe.Record QAProbe.ReadingPlan
open MRChecks.Tags MRChecks.ReadStep MRChecks.Predicate MRChecks.Patterns MeasureTheory
open scoped MeasureTheory
variable {q : Vertex (Fin l)} {I : Finset (Fin l)}
    {θ : ProbabilityMeasure (Records l Γ Λ)}
    {A' : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ Λ))}
    {E : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ)}
    {R : Cut A' q E} (fr : Frame R.aux q I)
    (F : r.Panel e.event) (D : Design F W)
    (hn : 1 < p^(m+1)) (M : Fin l → Catalogue K)
    (m₀ : Marking (decorated F hn M) Γ Λ)
    (event₀ : (∀ i, decorated F hn M i) → Prop)
    (draws : Options (decorated F hn M))


local notation "Y" => matrix fr F hn M draws
local notation "b₀" => first I
local notation "b₁" => last (l := l)
local notation "c₀" => first (insert D.o I)
local notation "hi" => QAProbe.ReadingPlan.upper F hn M q draws
local notation "lo" => Design.lower D hn M q fr.a draws
local notation "cols" => Design.columns D hn M q fr.a q draws

variable (eq : insert D.z W.J = I)
include eq

theorem actual_design : F.corner Y b₀ = lo := by
  rw [lower]
  funext i
  have iff : i ∈ I ↔ i ∈ W.J ∨ i = D.z := by rw [← eq]; simp [or_comm]
  by_cases h : i ∈ I
  · simp [Design.lower,QAProbe.ReadingPlan.upper,MRChecks.Patch.corner,h,iff.mp h]
  simp [Design.lower,QAProbe.ReadingPlan.upper,MRChecks.Patch.corner,h,mt iff.mpr h]

theorem old_design : F.corner Y c₀ = cols 0 := by
  rw [lower]
  funext i
  have iff : i ∈ insert D.o I ↔ i ∈ W.J ∨ i = D.z ∨ i = D.o := by
    rw [mem_insert,← eq,mem_insert]
    tauto
  simp [Design.columns,forget,Record.get,oldTags,QAProbe.Record.base,
    QAProbe.ReadingPlan.upper,MRChecks.Patch.corner,iff]

theorem shift_design : Panel.face F (F.corner Y c₀) (F.corner Y b₁) {D.o} = F.corner Y b₀ := by
  rw [actual_design fr F D hn M draws eq,old_design fr F D hn M draws eq]
  exact D.actual_lower hn M q fr.a q draws

theorem other_design (apart : ∀ i, Function.Injective (F.prime ∘ Y i)) :
    F.prime (F.corner Y c₀ D.o) ≠ F.prime (F.corner Y b₀ D.o) := by
  have out : D.o ∉ I := by rw [← eq]; simp [D.diff.symm,D.o_out]
  intro e
  have bad : c₀ D.o = b₀ D.o := apart _ e
  simp [first,out] at bad

end QAProbe.SampleFace
#print axioms QAProbe.SampleFace.actual_design
#print axioms QAProbe.SampleFace.old_design
#print axioms QAProbe.SampleFace.shift_design
#print axioms QAProbe.SampleFace.other_design
