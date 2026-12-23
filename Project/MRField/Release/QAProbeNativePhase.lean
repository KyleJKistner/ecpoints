import MRField.Release.QAProbeDesignBatch
import MRField.Release.QAProbePhase

/-! The actual two marked readings and the simultaneous observation
reported by a normalized design. Only the two fresh and anchor lifts
enter the phase. The reference uses the old options. -/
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

def unshifted (w : Triple (decorated F hn M)) : G₀ → ZMod p :=
  D.reading (forget F hn M w 0) (forget F hn M w 1)

def value (w : Triple (decorated F hn M)) : ZMod p :=
  D.unshifted hn M w (liftAt F hn M D.z (w 2 D.z)) -
    D.unshifted hn M w (liftAt F hn M D.z (w 0 D.z))

def seen (w : Triple (decorated F hn M)) : Report W :=
  if D.eligible (forget F hn M w) then some (D.span (forget F hn M w))
  else none

theorem seen_some (w : Triple (decorated F hn M)) (V : Observation W) :
    D.seen hn M w = some V ↔
      D.eligible (forget F hn M w) ∧ D.span (forget F hn M w) = V := by
  unfold seen
  split <;> simp_all only [Option.some.injEq,reduceCtorEq,true_and,false_and]

def ask : Question W → Triple (decorated F hn M) → Prop
  | .inl d, w => D.value hn M w = d
  | .inr i, w => D.seen hn M w = i

variable (code : Question W ↪ ℕ) (marking : Marking (decorated F hn M) Γ Λ)
  (event : (∀ j, decorated F hn M j) → Prop)
  (stored : Stores code (D.ask hn M) marking)
  (q anchor u : Vertex (Fin l)) (v : Options (decorated F hn M))

include stored in
theorem reported (u : Record.Tags l) :
    report code u ((marking.rules event).record v) = D.seen hn M (get u v) :=
  decode_unique _ _ fun i => stored.read event (.inr i) u v

include stored in
theorem phase_value (d : ZMod p) :
    (marking.rules event).record v ∈ phase code (phaseTags W.J D.z D.o q anchor) d ↔
    D.value hn M (get (phaseTags W.J D.z D.o q anchor) v) = d :=
  stored.read event (.inl d) _ v

abbrev refAt (v : Options (decorated F hn M)) :=
  D.unshifted hn M (get (phaseTags W.J D.z D.o q anchor) v)

include stored in
theorem phase_zero :
    D.refAt hn M q anchor v (liftAt F hn M D.z (v D.z (q D.z))) =
      D.refAt hn M q anchor v (liftAt F hn M D.z (v D.z (anchor D.z))) ↔
    (marking.rules event).record v ∈ phase code (phaseTags W.J D.z D.o q anchor) 0 := by
  rw [D.phase_value hn M code marking event stored q anchor v]
  have hf : get (phaseTags W.J D.z D.o q anchor) v 2 D.z = v D.z (q D.z) := by
    simp [Record.get,phaseTags]
  have ha : get (phaseTags W.J D.z D.o q anchor) v 0 D.z = v D.z (anchor D.z) := by
    simp [Record.get,phaseTags,Record.base]
  rw [value,sub_eq_zero,hf,ha]

theorem ref_old (ha : q D.z ≠ anchor D.z) (v w : Options (decorated F hn M))
    (co : Coincide ((mask (phaseTags W.J D.z D.o q anchor)).erase (D.z,q D.z)) v w) :
    D.refAt hn M q anchor v = D.refAt hn M q anchor w := by
  obtain ⟨e₀,e₁⟩ := depends W.J D.z D.o q anchor D.z_out ha v w co
  have ee (d : Fin 3) (h : get (phaseTags W.J D.z D.o q anchor) v d =
      get (phaseTags W.J D.z D.o q anchor) w d) :
      forget F hn M (get (phaseTags W.J D.z D.o q anchor) v) d =
        forget F hn M (get (phaseTags W.J D.z D.o q anchor) w) d := by
    unfold forget
    rw [h]
  unfold refAt unshifted
  rw [ee 0 e₀,ee 1 e₁]

abbrev columns (v : Options (decorated F hn M)) :=
  forget F hn M (get (oldTags W.J D.z D.o q anchor u) v)

/-- Equality of whole uncentered cochains, before Frobenius evaluation. -/
theorem swapped (ha : ∀ i, q i ≠ anchor i) (hu : ∀ i, anchor i ≠ u i)
    (H : Finset (Fin l)) (sub : H ⊆ W.J) :
    D.refAt hn M q anchor (permute _ (turns q u H) v) =
      D.reading (D.columns hn M q anchor u v 0)
        (alternative F W (D.columns hn M q anchor u v)
          (bits W.s.pads H,bits W.s.cells H)) := by
  have h₀ :
      forget F hn M (get (phaseTags W.J D.z D.o q anchor) (permute _ (turns q u H) v)) 0 =
        D.columns hn M q anchor u v 0 := by
    unfold columns forget
    rw [swap_base v sub ha hu]
  unfold refAt unshifted
  rw [h₀]
  apply D.reading_agree
  intro i hi
  rw [alternative_bits F W _ H hi]
  unfold columns forget
  rw [swap_alt v sub i]
  split <;> rfl

end Design
end QAProbe.Native
#print axioms QAProbe.Native.Design.seen_some
#print axioms QAProbe.Native.Design.reported
#print axioms QAProbe.Native.Design.phase_value
#print axioms QAProbe.Native.Design.phase_zero
#print axioms QAProbe.Native.Design.ref_old
#print axioms QAProbe.Native.Design.swapped
