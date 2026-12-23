import MRField.Release.QAProbeFlexible

/-! A mark-independent feasibility test. The second guard checks
the required finite face data of the unmarked triple. It never
enters the phase predicate. -/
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

variable (admissible : (Fin 3 → F.Vertex) → Prop)

def receipt (w : Triple (decorated F hn M)) : Report W :=
  if D.possible (forget F hn M w) ∧ admissible (forget F hn M w)
  then some (D.span (forget F hn M w)) else none

theorem receipt_iff (w : Triple (decorated F hn M)) (V : Observation W) :
    D.receipt hn M admissible w = some V ↔
      (D.possible (forget F hn M w) ∧ admissible (forget F hn M w)) ∧
        D.span (forget F hn M w) = V := by
  unfold receipt
  split <;> simp_all only [Option.some.injEq,reduceCtorEq,true_and,false_and]

def poll : Question W → Triple (decorated F hn M) → Prop
  | .inl d, w => D.value hn M w = d
  | .inr i, w => D.receipt hn M admissible w = i

variable (code : Question W ↪ ℕ) (marking : Marking (decorated F hn M) Γ Λ)
    (event : (∀ j, decorated F hn M j) → Prop)
    (stored : Stores code (D.poll hn M admissible) marking)
    (q anchor : Vertex (Fin l)) (v : Options (decorated F hn M))
include stored

theorem receipt_read (u : Record.Tags l) :
    report code u ((marking.rules event).record v) = D.receipt hn M admissible (get u v) :=
  decode_unique _ _ fun i => stored.read event (.inr i) u v

theorem poll_zero :
    D.refAt hn M q anchor v (liftAt F hn M D.z (v D.z (q D.z))) =
      D.refAt hn M q anchor v (liftAt F hn M D.z (v D.z (anchor D.z))) ↔
    (marking.rules event).record v ∈ phase code (phaseTags W.J D.z D.o q anchor) 0 := by
  have e : (marking.rules event).record v ∈ phase code (phaseTags W.J D.z D.o q anchor) 0 ↔
      D.value hn M (get (phaseTags W.J D.z D.o q anchor) v) = 0 :=
    stored.read event (.inl 0) _ v
  rw [e]
  have hf : get (phaseTags W.J D.z D.o q anchor) v 2 D.z = v D.z (q D.z) := by
    simp [Record.get,phaseTags]
  have ha : get (phaseTags W.J D.z D.o q anchor) v 0 D.z = v D.z (anchor D.z) := by
    simp [Record.get,phaseTags,Record.base]
  rw [value,sub_eq_zero,hf,ha]

end Design
end QAProbe.Native
#print axioms QAProbe.Native.Design.receipt_iff
#print axioms QAProbe.Native.Design.receipt_read
#print axioms QAProbe.Native.Design.poll_zero
