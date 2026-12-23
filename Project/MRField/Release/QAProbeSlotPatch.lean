import MRField.Release.QAProbeSlotCopies

/-! Explicit indices for every copy, including directions outside
the support. The moved vertex is exactly the new upper corner. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace QAProbe.Slot
open MRField.Arrays MRField.Phase QAProbe.Record
open MRChecks.Layout MRChecks.Relabel MRChecks.Tags MRChecks.ReadStep
open MRChecks.Predicate MRChecks.Patterns MRChecks.FiniteGrid MRChecks.Recenter
open Finset Filter MeasureTheory
open scoped Classical MeasureTheory Topology
variable {p l : ℕ} [Fact p.Prime] {Γ Λ : Type} (W : Plan p l Λ)
    {q : Vertex (Fin l)} {I : Finset (Fin l)}
    {θ : ProbabilityMeasure (Records l Γ Λ)}
    {A : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ Λ))}
    {E : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ)}
    {R : Cut A q E} (fr : Frame R.aux q I)
    {ν : ℕ → ProbabilityMeasure (Records l Γ Λ)} {g : Filter ℕ}
    (code : Question W ↪ ℕ)

variable (u : Vertex (Fin l)) (j : Slots l) (Z : Observation W)
local notation "L" => data fr W u
local notation "Y" => moving fr W u j
local notation "H" => support W j


variable (n : Names (data fr W u) (moving fr W u j) → Tag (Fin l))
    (v a : Vertex (Fin l)) (z : Tag (Fin l) → Bool)
    (hu : Disjoint (keep fr) (MRChecks.Predicate.tags u))

def changed (q u : Vertex (Fin l)) (j : Slots l) (z : Tag (Fin l) → Bool) :=
  (support W j).filter (fun i => z (selected q u j i))

def corner : Vertex (Fin l) :=
  MRChecks.Patch.corner v a (changed W q u j z)

def alternativeIndex (i : Fin l) (b c : Bool) : ℕ :=
  replace L Y n (MRChecks.Patch.corner v a (if c then H else ∅)) (if b then 2 else 1) i

def root : Vertex (Fin l) := replace L Y n v 0

theorem replacement {d : Fin 3} {i : Fin l} {a b : Vertex (Fin l)}
    (same : L d i = Y i → a i = b i) :
    replace L Y n a d i = replace L Y n b d i := by
  rw [replace,replace]
  split
  · rfl
  next h => exact same (not_ne_iff.mp h)

include hu in
theorem root_eq :
    replace L Y n (corner W u j v a z (q := q)) 0 = root W fr u j n v := by
  funext i
  apply replacement
  intro h
  have no : i ∉ H := by
    intro hi
    have he : start W fr i = choose q u j i := by
      rw [moving,MRChecks.Patch.corner,ite_eq_left hi] at h
      exact h
    exact (clean W fr j hu).2 i hi |>.2 he
  rw [corner,MRChecks.Patch.corner,changed,ite_eq_right (fun h => no (mem_filter.mp h).1)]

theorem alt_at (i : Fin l) (b : Bool) (hi : i ∈ H) :
    L (if b then 2 else 1) i = (label q u (i,b)).2 := by
  cases b <;> simp [data,oldTags,alt,sub W j hi,label]

theorem alternative_eq (i : Fin l) (b : Bool) :
    replace L Y n (corner W u j v a z (q := q)) (if b then 2 else 1) i =
      alternativeIndex W fr u j n v a i b (z (label q u (i,b))) := by
  apply replacement
  intro h
  by_cases hi : i ∈ H
  · rw [alt_at W fr u j i b hi,moving,MRChecks.Patch.corner,ite_eq_left hi] at h
    have e : label q u (i,b) = selected q u j i := Prod.ext rfl h
    rw [e]
    by_cases hz : z (selected q u j i) <;> simp [corner,MRChecks.Patch.corner,changed,hi,hz]
  by_cases hz : z (label q u (i,b)) <;> simp [corner,MRChecks.Patch.corner,changed,hi,hz]

theorem selected_at (i : Fin l) (hi : i ∈ H) :
    L (if bit j i then 2 else 1) i = Y i := by
  rw [alt_at W fr u j i _ hi,moving,MRChecks.Patch.corner,ite_eq_left hi]
  rfl

theorem endpoint (i : Fin l) (hi : i ∈ H) (b : Bool) :
    alternativeIndex W fr u j n v a i (bit j i) b = if b then a i else v i := by
  have h := selected_at W fr u j i hi
  rw [alternativeIndex,replace,dite_eq_right (not_not.mpr h)]
  cases b <;> simp [MRChecks.Patch.corner,hi]

theorem root_out (i : Fin l) (hi : i ∉ H) : root W fr u j n v i = v i := by
  have eq : L 0 i = Y i := by
    rw [moving,MRChecks.Patch.corner,ite_eq_right hi]
    rfl
  rw [root,replace,dite_eq_right (not_not.mpr eq)]

end QAProbe.Slot
#print axioms QAProbe.Slot.replacement
#print axioms QAProbe.Slot.root_eq
#print axioms QAProbe.Slot.alt_at
#print axioms QAProbe.Slot.alternative_eq
#print axioms QAProbe.Slot.selected_at
#print axioms QAProbe.Slot.endpoint
#print axioms QAProbe.Slot.root_out
