import MRField.Release.QAProbeNativePhase
import MRField.Release.QAProbeWorkingDesign

/-! Only report a joint span when the old arithmetic holds and the
individual coefficients can be lifted in the claimed lattices. The
integral test here is independent of the two queried Frobenius lifts. -/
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
namespace Sheets
variable {S : Shape A m t W} (T : Sheets S) (F : r.Panel e.event) (E : ByOption F)
     (hn : 1 < p^(m+1)) (M : Fin l → Catalogue K)

local notation "D" => T.design F E

def Exact (cols : Fin 3 → F.Vertex) : Prop :=
  ∀ j, active W j → T.Fits F (cols 0) (slotAlt F cols j) (j.image Prod.fst)

def seen (w : Record.Triple (decorated F hn M)) : Report W :=
  if T.Exact F (forget F hn M w) then (D).seen hn M w else none

theorem seen_some (w : Record.Triple (decorated F hn M)) (V : Observation W) :
    T.seen F E hn M w = some V ↔
      (D).eligible (forget F hn M w) ∧ (D).span (forget F hn M w) = V ∧
        T.Exact F (forget F hn M w) := by
  rw [seen]
  split
  next h => simp only [h, and_true, Design.seen_some]
  next h => simp only [h, and_false, reduceCtorEq]

def ask : Question W → Record.Triple (decorated F hn M) → Prop
  | .inl d, w => (D).value hn M w = d
  | .inr i, w => T.seen F E hn M w = i

variable (code : Question W ↪ ℕ) (marking : Marking (decorated F hn M) Γ Λ)
  (event : (∀ j, decorated F hn M j) → Prop)
  (stored : Stores code (T.ask F E hn M) marking)
  (q anchor u : Vertex (Fin l)) (v : Options (decorated F hn M))

include stored in
theorem reported (u : Record.Tags l) :
    report code u ((marking.rules event).record v) = T.seen F E hn M (get u v) :=
  decode_unique _ _ fun i => stored.read event (.inr i) u v

include stored in
theorem phase_value (d : ZMod p) :
    (marking.rules event).record v ∈ phase code (phaseTags W.J S.z S.o q anchor) d ↔
    (D).value hn M (get (phaseTags W.J S.z S.o q anchor) v) = d :=
  stored.read event (.inl d) _ v

include stored in
theorem phase_zero :
    (D).refAt hn M q anchor v (liftAt F hn M S.z (v S.z (q S.z))) =
      (D).refAt hn M q anchor v (liftAt F hn M S.z (v S.z (anchor S.z))) ↔
    (marking.rules event).record v ∈ phase code (phaseTags W.J S.z S.o q anchor) 0 := by
  rw [T.phase_value F E hn M code marking event stored q anchor v]
  have hf : get (phaseTags W.J S.z S.o q anchor) v 2 S.z = v S.z (q S.z) := by
    simp [Record.get,phaseTags]
  have ha : get (phaseTags W.J S.z S.o q anchor) v 0 S.z = v S.z (anchor S.z) := by
    simp [Record.get,phaseTags,Record.base]
  change (D).refAt hn M q anchor v (liftAt F hn M S.z _) = _ ↔
    (D).unshifted hn M (get (phaseTags W.J S.z S.o q anchor) v) (liftAt F hn M S.z (get (phaseTags W.J S.z S.o q anchor) v 2 S.z)) -
    (D).unshifted hn M (get (phaseTags W.J S.z S.o q anchor) v) (liftAt F hn M S.z (get (phaseTags W.J S.z S.o q anchor) v 0 S.z)) = 0
  rw [sub_eq_zero,hf,ha]
  rfl

end Sheets
end QAProbe.Native
#print axioms QAProbe.Native.Sheets.seen_some
#print axioms QAProbe.Native.Sheets.reported
#print axioms QAProbe.Native.Sheets.phase_value
#print axioms QAProbe.Native.Sheets.phase_zero
