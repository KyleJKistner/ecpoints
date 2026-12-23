import MRField.Release.QAProbeSampleSurface
import MRField.Release.QAProbeWorkingSample

/-! The two-option panel seen by the single sample. Every proper
corner and the old reference are identified using the two physical
indices of the frame. -/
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
    {S : Shape A m t W} (T : Sheets S) (F : r.Panel e.event) (E₀ : ByOption F)
    (hn : 1 < p^(m+1)) (M : Fin l → Catalogue K)
    (m₀ : Marking (decorated F hn M) Γ Λ)
    (event₀ : (∀ i, decorated F hn M i) → Prop)
    (draws : Options (decorated F hn M))


def first (H : Finset (Fin l)) (i : Fin l) : Fin 2 :=
  if i ∈ H then 0 else 1

def last (_ : Fin l) : Fin 2 := 1

def matrix : F.Matrix 2 :=
  fun i d => F.unmark hn i (Catalogue.marks F (M i)) (draws i (Marked.pair fr i d))

local notation "Y" => matrix fr F hn M draws
local notation "b₀" => first I
local notation "b₁" => last (l := l)
local notation "A₁" => QAProbe.ReadingPlan.upper F hn M q draws
local notation "D" => T.design F E₀
local notation "a₀" => Design.lower D hn M q fr.a draws
local notation "cols" => Design.columns D hn M q fr.a q draws

theorem lower (K : Finset (Fin l)) :
    F.corner Y (first K) = upper F hn M (MRChecks.Patch.corner q fr.a K) draws := by
  funext i
  by_cases h : i ∈ K <;> simp [Experiment.Axes.Panel.corner,matrix,Marked.pair,first,
    QAProbe.ReadingPlan.upper,MRChecks.Patch.corner,h]

theorem high : F.corner Y b₁ = A₁ := rfl

theorem row (H : Finset (Fin l)) :
    QAInterp.vertex b₀ b₁ H = first (I \ H) := by
  funext i
  by_cases h : i ∈ H <;> simp [QAInterp.vertex,h,last,first]

theorem vertex (H : Finset (Fin l)) :
    F.corner Y (QAInterp.vertex b₀ b₁ H) =
      upper F hn M (MRChecks.Patch.corner q fr.a (I \ H)) draws := by
  rw [row (I := I) H,lower]

theorem moved (H K : Finset (Fin l)) :
    Panel.face F (F.corner Y (first K)) A₁ H = upper F hn M
      (MRChecks.Patch.corner (MRChecks.Patch.corner q fr.a K) q H) draws := by
  rw [lower]
  funext i
  by_cases h : i ∈ H <;>
    simp [Panel.face,QAProbe.ReadingPlan.upper,MRChecks.Patch.corner,h]

theorem anchored (H K : Finset (Fin l)) (sub : H ⊆ K) (i : Fin l) (hi : i ∈ H) :
    upper F hn M fr.a draws i = F.corner Y (first K) i := by
  rw [lower]
  simp [QAProbe.ReadingPlan.upper,MRChecks.Patch.corner,sub hi]

theorem index_ne : first I fr.z ≠ b₁ fr.z := by
  simp [first,last,fr.hz]

variable (hz : S.z = fr.z) (ho : S.o = fr.o) (eq : W.J = I.erase fr.z)

include hz eq
omit [NumberField k] in
theorem directions : insert S.z W.J = I := by rw [hz,eq,insert_erase fr.hz]

theorem actual : F.corner Y b₀ = a₀ := by
  rw [lower]
  funext i
  have iff : i ∈ I ↔ i ∈ W.J ∨ i = S.z := by
    conv => lhs; rw [← directions fr hz eq]
    simp [or_comm]
  by_cases hi : i ∈ I
  · simp [Design.lower,Sheets.design,QAProbe.ReadingPlan.upper,MRChecks.Patch.corner,hi,iff.mp hi]
  simp [Design.lower,Sheets.design,QAProbe.ReadingPlan.upper,MRChecks.Patch.corner,hi,mt iff.mpr hi]

include ho in
theorem old : F.corner Y (first (insert fr.o I)) = cols 0 := by
  rw [lower]
  funext i
  have iff : i ∈ insert fr.o I ↔ i ∈ W.J ∨ i = S.z ∨ i = S.o := by
    rw [mem_insert,← ho,← directions fr hz eq,mem_insert]
    tauto
  simp [Design.columns,Sheets.design,forget,Record.get,oldTags,QAProbe.Record.base,
    QAProbe.ReadingPlan.upper,MRChecks.Patch.corner,iff]

end QAProbe.SampleFace
#print axioms QAProbe.SampleFace.lower
#print axioms QAProbe.SampleFace.high
#print axioms QAProbe.SampleFace.row
#print axioms QAProbe.SampleFace.vertex
#print axioms QAProbe.SampleFace.moved
#print axioms QAProbe.SampleFace.anchored
#print axioms QAProbe.SampleFace.index_ne
#print axioms QAProbe.SampleFace.directions
#print axioms QAProbe.SampleFace.actual
#print axioms QAProbe.SampleFace.old
