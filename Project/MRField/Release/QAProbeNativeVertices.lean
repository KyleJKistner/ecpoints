import MRField.Release.QAProbeNativeRule
import MRField.Release.QAProbeMarkedCorner

/-! The reference read by the phase program on the displayed corner.
Only proper-face integrality on one extra o-face is needed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 6400
namespace QAProbe.Native
open MRField MRField.Sampling MRField.Phase MRField.Arrays QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions MRChecks.Tags MRChecks.Relabel
open Panel Record
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Γ Λ : Type} {W : Plan p l Λ}

local notation "G₀" => GK (Arch.number k)


open QAProbe.ReadingPlan
namespace Design
variable (D : Design F W) (hn : 1 < p^(m+1)) (M : Fin l → Catalogue K)

variable (q anchor u : Vertex (Fin l)) (v : Options (decorated F hn M))

def lower : F.Vertex :=
  fun i => F.unmark hn i (Catalogue.marks F (M i))
    (v i (if i ∈ W.J ∨ i = D.z then anchor i else q i))

local notation "cols" => D.columns hn M q anchor u v
local notation "hi" => ReadingPlan.upper F hn M q v
local notation "lo" => D.lower hn M q anchor v

theorem actual_lower : face F (cols 0) hi {D.o} = lo := by
  funext i
  by_cases ho : i = D.o
  · subst i
    simp [Panel.face,ReadingPlan.upper,lower,D.o_out,D.diff.symm]
  simp [Panel.face,ho,lower,columns,forget,Record.get,oldTags,Record.base]

theorem actual_upper : face F lo hi (insert D.z W.J) = hi := by
  funext i
  by_cases hz : i = D.z
  · subst i; simp [Panel.face]
  by_cases hm : i ∈ W.J
  · simp [Panel.face,hm]
  simp [Panel.face,lower,ReadingPlan.upper,hz,hm]

include u in
theorem reference : D.refAt hn M q anchor v = D.reading (cols 0) hi := by
  change D.reading (cols 0) (cols 1) = _
  apply D.reading_agree
  intro j hj
  simp [ReadingPlan.upper,columns,forget,Record.get,oldTags,alt,hj]

theorem lower_z :
    F.unmark hn D.z (Catalogue.marks F (M D.z)) (v D.z (anchor D.z)) = (lo) D.z := by
  simp [lower]

end Design

namespace Shape
variable (S : Shape A m t W) (F : r.Panel e.event) (E : ByOption F)
    (hn : 1 < p^(m+1)) (M : Fin l → Catalogue K)
    (q anchor : Vertex (Fin l)) (v : Options (decorated F hn M))

local notation "D" => S.design F E
local notation "cols" => Design.columns D hn M q anchor q v
local notation "hi" => ReadingPlan.upper F hn M q v
local notation "lo" => Design.lower D hn M q anchor v

theorem displayed_reference (extra : S.Extra F (cols 0) hi) :
    (D).refAt hn M q anchor v = (D).reading lo hi := by
  rw [(D).reference hn M q anchor q v,← S.extra F E (cols 0) hi extra]
  rw [show S.o = (D).o from rfl,(D).actual_lower hn M q anchor q v]

end Shape
end QAProbe.Native
#print axioms QAProbe.Native.Design.actual_lower
#print axioms QAProbe.Native.Design.actual_upper
#print axioms QAProbe.Native.Design.reference
#print axioms QAProbe.Native.Design.lower_z
#print axioms QAProbe.Native.Shape.displayed_reference
