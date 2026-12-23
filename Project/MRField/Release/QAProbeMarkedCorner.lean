import MRField.Release.QAProbeDisplayed
import MRField.Release.QAProbePhase

/-! Identify the marked test with the displayed puncture. The old flag
uses the triple at o=0 and z=0. The upper vertex uses the actual sample
q in every direction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 6400
namespace QAProbe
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

namespace ReadingPlan
variable (P : ReadingPlan A m t W) (F) (hn : 1 < p^(m+1))
  (M : Fin l → Catalogue K)

open Inflation MRChecks.Cochains
variable (q anchor u : Vertex (Fin l)) (v : Options (decorated F hn M))

def upper : F.Vertex :=
  fun i => F.unmark hn i (Catalogue.marks F (M i)) (v i (q i))

def lower : F.Vertex :=
  fun i => F.unmark hn i (Catalogue.marks F (M i))
    (v i (if i ∈ W.J ∨ i = P.z then anchor i else q i))

def firstBox (W : Plan p l Λ) : Boxes W := (bits W.s.pads ∅,bits W.s.cells ∅)

local notation "cols" => P.columns F hn M q anchor u v
local notation "hi" => upper F hn M q v
local notation "lo" => P.lower F hn M q anchor v

theorem actual_lower : face F (cols 0) hi {P.o} = lo := by
  funext i
  by_cases ho : i = P.o
  · subst i
    simp [Panel.face,upper,lower,P.o_out,P.diff.symm]
  simp [Panel.face,ho,lower,columns,forget,Record.get,oldTags,Record.base]

theorem actual_upper : face F lo hi (insert P.z W.J) = hi := by
  funext i
  by_cases hz : i = P.z
  · subst i; simp [Panel.face]
  by_cases hm : i ∈ W.J
  · simp [Panel.face,hm]
  simp [Panel.face,lower,upper,hz,hm]

theorem actual_alternative (i : Fin l) (h : i ∈ W.J) :
    hi i = alternative F W cols (firstBox W) i := by
  rw [firstBox,alternative_bits F W _ _ h]
  simp [upper,columns,forget,Record.get,oldTags,alt,h]

variable [act : DistribMulAction (GK (Arch.number k)) (ZMod p)]

theorem actual_reference :
    P.refAt F hn M q anchor v = P.reading F (cols 0) (alternative F W cols (firstBox W)) := by
  change P.reading F (cols 0) (cols 1) = _
  apply P.reading_agree
  intro i hi₀
  rw [firstBox,alternative_bits F W _ _ hi₀]
  simp

theorem actual_menu (adm : P.admissible F cols) :
    P.refAt F hn M q anchor v = ((P.portfolio F).data (P.entry F cols adm)).topAt (firstBox W) :=
  P.actual_reference F hn M q anchor u v

omit act in
theorem actual_cup (D : P.Lattices)
    (H : D.Enlarged F cols (firstBox W) hi)
    (Q : D.BoxAt F lo hi) : P.cupAt F (cols 0) (alternative F W cols (firstBox W)) =
      Q.twin.oldCup := by
  have e := P.actual_lower F hn M q anchor u v
  revert Q
  rw [← e]
  exact fun Q => (H.displayed_cup Q (fun _ _ => rfl)).symm

theorem phase_fields (D : P.Lattices)
    (H : D.Enlarged F cols (firstBox W) hi)
    (Q : D.BoxAt F lo hi) (adm : P.admissible F cols) :
    Inflated (P.sites F (cols 0) (alternative F W cols (firstBox W))) (P.refAt F hn M q anchor v) ∧
    ∀ g h, d1 (P.refAt F hn M q anchor v) g h = Q.twin.oldCup g h := by
  rw [P.actual_reference F hn M q anchor u v,← P.actual_cup F hn M q anchor u v D H Q]
  exact P.solved F _ _ ((witness adm).primitive _)

end ReadingPlan
end QAProbe

#print axioms QAProbe.ReadingPlan.actual_lower
#print axioms QAProbe.ReadingPlan.actual_upper
#print axioms QAProbe.ReadingPlan.actual_alternative
#print axioms QAProbe.ReadingPlan.actual_reference
#print axioms QAProbe.ReadingPlan.actual_menu
#print axioms QAProbe.ReadingPlan.actual_cup
#print axioms QAProbe.ReadingPlan.phase_fields
