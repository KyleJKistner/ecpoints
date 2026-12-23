import MRField.Release.QAProbeSlotIndices
import MRField.Release.QAProbeWorkingFlags

/-! The three-column old matrix in the panel. The two alternatives
selected by any pad row and cell column are read at one represented
vertex of the matrix, with z anchored and o displayed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6200
namespace QAProbe.Slot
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
  {r : e.Axes l} {F : r.Panel e.event} {Γ Λ : Type} (W : Plan p l Λ)

open Panel

open MRChecks.Relabel QAProbe.Native
open MRField.Arrays QAProbe.Record QAProbe.ReadingPlan
open MRChecks.Tags MRChecks.ReadStep MRChecks.Predicate MRChecks.Patterns MeasureTheory
open scoped MeasureTheory
variable {q : Vertex (Fin l)} {I : Finset (Fin l)} {U' : Finset (Tag (Fin l))}
    (fr : Frame U' q I) (u : Vertex (Fin l))
    (F : r.Panel e.event) (hn : 1 < p^(m+1)) (M : Fin l → Catalogue K)
    (draws : Options (decorated F hn M))

def matrix : F.Matrix 3 :=
  fun i d => F.unmark hn i (Catalogue.marks F (M i)) (draws i (indices fr u i d))

def columns := forget F hn M (get (oldTags W.J fr.z fr.o q fr.a u) draws)

local notation "Y" => matrix fr u F hn M draws
local notation "cols" => columns W fr u F hn M draws
local notation "b₀" => lowerIndex W fr
local notation "b₁" => upperIndex W fr

theorem origin_eq :
    F.corner Y b₀ = upper F hn M (start W fr) draws := by
  funext i
  exact congrArg (fun t => F.unmark hn i (Catalogue.marks F (M i)) (draws i t)) (index_start W fr u i)

theorem anchor : F.corner Y b₀ = cols 0 := origin_eq W fr u F hn M draws

theorem matrix_corner (B H : Finset (Fin l)) (hH : H ⊆ insert fr.o W.J) :
    F.corner Y (QAInterp.vertex b₀ (b₁ B) H) =
      upper F hn M (MRChecks.Patch.corner (start W fr) (second q u B) H) draws := by
  funext i
  exact congrArg (fun t => F.unmark hn i (Catalogue.marks F (M i)) (draws i t))
    (index_corner W fr u B H hH i)

theorem matrix_end (B : Finset (Fin l)) (i : Fin l) (hi : i ∈ insert fr.o W.J) :
    F.corner Y (b₁ B) i = upper F hn M (second q u B) draws i :=
  congrArg (fun t => F.unmark hn i (Catalogue.marks F (M i)) (draws i t)) (index_end W fr u B i hi)

theorem listed_at (b : Fin 3) (i : Fin l) : ∃ w, cols b i = Y i w := by
  obtain ⟨w,hw⟩ := listed W fr u b i
  exact ⟨w,congrArg (fun t => F.unmark hn i (Catalogue.marks F (M i)) (draws i t)) hw⟩

theorem inside (b : Fin 3) (i : Fin l) (hi : i ∈ W.J) : cols b i = Y i b :=
  congrArg (fun t => F.unmark hn i (Catalogue.marks F (M i)) (draws i t)) (on_J W fr u b i hi)

theorem separated (apart : ∀ i, Function.Injective (F.prime ∘ Y i)) : Apart F W cols := by
  intro i hi a b h
  change F.prime (cols a i) = F.prime (cols b i) at h
  have ha := pads_in W hi
  rw [inside W fr u F hn M draws a i ha,inside W fr u F hn M draws b i ha] at h
  exact apart i h

theorem matched (d : Boxes W) (i : Fin l) (hi : i ∈ W.J) :
    F.corner Y (b₁ (switches W d)) i = Panel.alternative F W cols d i := by
  change Y i (upperIndex W fr (switches W d) i) = _
  rw [upperIndex,ite_eq_left (mem_insert_of_mem hi),Panel.alternative]
  have one := inside W fr u F hn M draws 1 i hi
  have two := inside W fr u F hn M draws 2 i hi
  by_cases hp : i ∈ W.s.pads
  · rw [dite_eq_left hp]
    by_cases h : d.1 ⟨i,hp⟩ <;> simp [switches,hp,h,one,two,hi]
  have hc : i ∈ W.s.cells := mem_sdiff.mpr ⟨hi,hp⟩
  rw [dite_eq_right hp,dite_eq_left hc]
  by_cases h : d.2 ⟨i,hc⟩ <;> simp [switches,hp,hc,h,one,two,hi]

end QAProbe.Slot
#print axioms QAProbe.Slot.origin_eq
#print axioms QAProbe.Slot.anchor
#print axioms QAProbe.Slot.matrix_corner
#print axioms QAProbe.Slot.matrix_end
#print axioms QAProbe.Slot.listed_at
#print axioms QAProbe.Slot.inside
#print axioms QAProbe.Slot.separated
#print axioms QAProbe.Slot.matched
