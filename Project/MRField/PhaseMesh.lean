import MRField.PhaseState
import MRField.RecordLaw

/-!
# Locating a finite set of record indices in the two rows

All old indices other than the reserved alternatives are read in the
first row. The second row supplies independent alternatives.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField.Phase
open Finset Function MRChecks MRChecks.Box
open MRField.Sampling.Uniform MRField.Sites
open scoped BigOperators Classical
variable {I : Type} [DecidableEq I] [Fintype I]
  {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] {M : ℕ}

open Arrays MRChecks.Tags MRChecks.Relabel
variable {x u : Vertex I} {S : Finset (Tag I)}

structure Mesh (x u : Vertex I) (M : ℕ) : Prop where
  below : ∀ i, x i < M
  distinct : ∀ i, x i ≠ u i
  spare : ∀ i, u i < M

def inside (M : ℕ) (S : Finset (Tag I)) := ∀ t ∈ S, t.2 < M

omit [DecidableEq I] in
theorem mesh_exists (h : ∀ i, x i ≠ u i) (S : Finset (Tag I)) :
    ∃ M, Mesh x u M ∧ inside M S := by
  let m := univ.sup x + univ.sup u + S.sup Prod.snd
  refine ⟨m+1,⟨fun i => ?_,h,fun i => ?_⟩,fun t ht => ?_⟩
  · have := le_sup (s := univ) (f := x) (mem_univ i)
    omega
  · have := le_sup (s := univ) (f := u) (mem_univ i)
    omega
  · have := le_sup (f := Prod.snd) ht
    omega

namespace Mesh
variable (D : Mesh x u M)

def slot (D : Mesh x u M) (i : I) : Fin M := ⟨x i,D.below i⟩

def index (x u : Vertex I) (M : ℕ) (i : I) (t : Fin (M+M)) : ℕ :=
  Equiv.swap (u i) (M+x i) t.val

omit [Fintype I] [DecidableEq I] in
theorem injective (x u : Vertex I) (M : ℕ) (i : I) : Injective (index x u M i) :=
  (Equiv.swap _ _).injective.comp Fin.val_injective

def extend (v : Grid X (M+M)) : Options X :=
  fun i n => if n = u i then v i (Fin.natAdd M (D.slot i))
    else if h : n < M then v i (Fin.castAdd M ⟨n,h⟩)
    else v i (Fin.castAdd M (D.slot i))

def decode (w : Matrix X M) := D.extend (halves w)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem original (z : Options X) (i : I) (n : ℕ) (hn : n < M) :
    D.extend (subgrid X (index x u M) z) i n = z i n := by
  by_cases h : n = u i
  · subst n
    simp only [extend,ite_true,subgrid,index,Fin.val_natAdd,slot,Equiv.swap_apply_right]
  simp only [extend,ite_eq_right h,dite_eq_left hn,subgrid,index,Fin.val_castAdd]
  rw [Equiv.swap_apply_of_ne_of_ne h (by omega)]

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem first (w : Matrix X M) (i : I) (n : ℕ) (hn : n < M) (h : n ≠ u i) :
    D.decode w i n = w ((i,⟨n,hn⟩),false) i := by
  unfold decode extend halves
  rw [ite_eq_right h,dite_eq_left hn,Fin.append_left]

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem second (w : Matrix X M) (i : I) :
    D.decode w i (u i) = w ((i,D.slot i),true) i := by
  unfold decode extend halves
  rw [ite_eq_left rfl,Fin.append_right]

variable [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace (Space I Y)]

open MeasureTheory
theorem law (R : Rules X Y) {E : Set (Space I Y)} (hc : E ∈ tests I Y S)
    (hi : inside M S) :
    (R.law : Measure (Space I Y)).real E = prob (fun w => R.record (D.decode w) ∈ E) := by
  change ((draw X).map R.record).real _ = prob (fun w => R.record (D.extend (halves w)) ∈ E)
  rw [distribution (fun v => R.record (D.extend v) ∈ E),← subgrid_prob X (injective x u M),
    Measure.real,Measure.real,Measure.map_apply R.measurable hc.1.isOpen.measurableSet]
  congr 2
  ext z
  exact hc.2 _ _ (R.locality fun i n hn => (D.original z i n (hi _ hn)).symm)

end Mesh
end MRField.Phase
#print axioms MRField.Phase.Mesh.law
