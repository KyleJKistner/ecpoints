import MRField.Release.QAProbeChoice
import MRField.Release.QAProbeReport

/-! Reading the scalar phase from marked options. All old predicates
first forget the markings. The phase alone uses the two Frobenius lifts
in direction z. Its reference is independent of the fresh option. -/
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

abbrev decorated (j : Fin l) := F.Marked hn j (Catalogue.marks F (M j))

def forget (w : Triple (decorated F hn M)) : Fin 3 → F.Vertex :=
  fun d j => F.unmark hn j (Catalogue.marks F (M j)) (w d j)

abbrev liftAt (z : Fin l) (y : decorated F hn M z) : G₀ :=
  incl h (Catalogue.point F (M z) (hn := hn) (z := z) y)

variable [act : DistribMulAction (GK (Arch.number k)) (ZMod p)]

def unshifted (w : Triple (decorated F hn M)) : G₀ → ZMod p :=
  P.reading F (forget F hn M w 0) (forget F hn M w 1)

def value (w : Triple (decorated F hn M)) : ZMod p :=
  P.unshifted F hn M w (liftAt F hn M P.z (w 2 P.z)) -
    P.unshifted F hn M w (liftAt F hn M P.z (w 0 P.z))

def seen (w : Triple (decorated F hn M)) : Report W :=
  if P.admissible F (forget F hn M w) then some (P.red.span F P.z P.ht (forget F hn M w))
  else none

theorem seen_some (w : Triple (decorated F hn M)) (V : Observation W) :
    P.seen F hn M w = some V ↔
      P.admissible F (forget F hn M w) ∧ P.red.span F P.z P.ht (forget F hn M w) = V := by
  unfold seen
  split <;> simp_all only [Option.some.injEq,reduceCtorEq,true_and,false_and]

def ask : Question W → Triple (decorated F hn M) → Prop
  | .inl d, w => P.value F hn M w = d
  | .inr i, w => P.seen F hn M w = i

variable (code : Question W ↪ ℕ) (marking : Marking (decorated F hn M) Γ Λ)
  (event : (∀ j, decorated F hn M j) → Prop)
  (stored : Stores code (P.ask F hn M) marking)
  (q anchor u : Vertex (Fin l)) (v : Options (decorated F hn M))

include stored in
theorem reported (u : Record.Tags l) :
    report code u ((marking.rules event).record v) = P.seen F hn M (get u v) :=
  decode_unique _ _ fun i => stored.read event (.inr i) u v

include stored in
theorem phase_value (d : ZMod p) :
    (marking.rules event).record v ∈ phase code (phaseTags W.J P.z P.o q anchor) d ↔
    P.value F hn M (get (phaseTags W.J P.z P.o q anchor) v) = d :=
  stored.read event (.inl d) _ v

abbrev refAt (v : Options (decorated F hn M)) :=
  P.unshifted F hn M (get (phaseTags W.J P.z P.o q anchor) v)

include stored in
theorem phase_zero :
    P.refAt F hn M q anchor v (liftAt F hn M P.z (v P.z (q P.z))) =
      P.refAt F hn M q anchor v (liftAt F hn M P.z (v P.z (anchor P.z))) ↔
    (marking.rules event).record v ∈ phase code (phaseTags W.J P.z P.o q anchor) 0 := by
  rw [P.phase_value F hn M code marking event stored q anchor v]
  have hf : get (phaseTags W.J P.z P.o q anchor) v 2 P.z = v P.z (q P.z) := by
    simp [Record.get,phaseTags]
  have ha : get (phaseTags W.J P.z P.o q anchor) v 0 P.z = v P.z (anchor P.z) := by
    simp [Record.get,phaseTags,Record.base]
  rw [value,sub_eq_zero,hf,ha]

theorem ref_old (ha : q P.z ≠ anchor P.z) (v w : Options (decorated F hn M))
    (co : Coincide ((mask (phaseTags W.J P.z P.o q anchor)).erase (P.z,q P.z)) v w) :
    P.refAt F hn M q anchor v = P.refAt F hn M q anchor w := by
  obtain ⟨e₀,e₁⟩ := depends W.J P.z P.o q anchor P.z_out ha v w co
  have ee (d : Fin 3) (h : get (phaseTags W.J P.z P.o q anchor) v d =
      get (phaseTags W.J P.z P.o q anchor) w d) :
      forget F hn M (get (phaseTags W.J P.z P.o q anchor) v) d =
        forget F hn M (get (phaseTags W.J P.z P.o q anchor) w) d := by
    unfold forget
    rw [h]
  unfold refAt unshifted
  rw [ee 0 e₀,ee 1 e₁]

abbrev columns (v : Options (decorated F hn M)) :=
  forget F hn M (get (oldTags W.J P.z P.o q anchor u) v)

/-- Equality of whole uncentered cochains, before Frobenius evaluation. -/
theorem swapped (ha : ∀ i, q i ≠ anchor i) (hu : ∀ i, anchor i ≠ u i)
    (H : Finset (Fin l)) (sub : H ⊆ W.J) :
    P.refAt F hn M q anchor (permute _ (turns q u H) v) =
      P.reading F (P.columns F hn M q anchor u v 0)
        (alternative F W (P.columns F hn M q anchor u v)
          (bits W.s.pads H,bits W.s.cells H)) := by
  have h₀ :
      forget F hn M (get (phaseTags W.J P.z P.o q anchor) (permute _ (turns q u H) v)) 0 =
        P.columns F hn M q anchor u v 0 := by
    unfold columns forget
    rw [swap_base v sub ha hu]
  unfold refAt unshifted
  rw [h₀]
  apply P.reading_agree
  intro i hi
  rw [alternative_bits F W _ H hi]
  unfold columns forget
  rw [swap_alt v sub i]
  split <;> rfl

end ReadingPlan
end QAProbe
#print axioms QAProbe.ReadingPlan.seen_some
#print axioms QAProbe.ReadingPlan.reported
#print axioms QAProbe.ReadingPlan.phase_value
#print axioms QAProbe.ReadingPlan.phase_zero
#print axioms QAProbe.ReadingPlan.ref_old
#print axioms QAProbe.ReadingPlan.swapped
