import MRChecks.Directions
import MRChecks.Blocks

/-!
# Building the two inertia strings from the selected triple

The two orders use the same disjoint subsets of the first two blocks
and the same three normalized directions. Each string is listed with
its innermost inertia last.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Indexing
open Finset MRChecks.Blocks MRChecks.Directions

variable {k : ℕ} {w : Order k} {n d : ℕ} {a b z : Fin k}

def initial (w : Order k) (j : ℕ) := Finset.univ.filter fun i => (w i).val < j

theorem size (w : Order k) {j : ℕ} (fits : j ≤ k) : #(initial w j) = j := by
  have bij : #(initial w j) = #(Finset.range j) := by
    refine card_bij (fun i _ => (w i).val) (fun i h => mem_range.mpr (mem_filter.mp h).2)
      (fun i _ l _ e => w.injective (Fin.ext e)) ?_
    intro m hm
    have lt := mem_range.mp hm
    exact ⟨w.symm ⟨m,lt.trans_le fits⟩,by simp [initial,lt],by simp⟩
  rw [bij,card_range]

def normal {J : Finset (Fin k)} (s : Split J) (a b : Fin k) :=
  (∃ u, s.l = u ++ [a]) ∧ (∃ v, s.r = v ++ [b])

theorem divide {J P : Finset (Fin k)} (sub : P ⊆ J) (ha : a ∈ P) (hb : b ∈ P)
    (ab : a ≠ b) : ∃ s : Split J, normal s a b ∧ s.pads = P := by
  let t := ((P.erase a).erase b).toList
  have eq : (t ++ [b]).toFinset = P.erase a := by
    ext i
    simp only [List.mem_toFinset,List.mem_append,List.mem_singleton,t,Finset.mem_toList,
      mem_erase]
    by_cases h : i = b
    · subst i; simp [ab.symm,hb]
    · simp [h]
  have nd : (t ++ [b]).Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _,by simp,?_⟩
    simp [t]
    exact fun _ h _ _ => h
  let s : Split J := {
    l := [a]
    r := t ++ [b]
    nl := by simp
    nr := by simp
    hl := by simp
    hr := nd
    il := by simp [sub ha]
    ir := by rw [eq]; exact (erase_subset _ _).trans sub
    dis := by rw [eq]; simp }
  refine ⟨s,⟨⟨[],rfl⟩,⟨t,rfl⟩⟩,?_⟩
  change [a].toFinset ∪ (t ++ [b]).toFinset = P
  rw [eq]
  simpa using insert_erase ha

theorem total {J : Finset (Fin k)} (s : Split J) : s.l.length + s.r.length = #s.pads := by
  rw [Split.pads,card_union_of_disjoint s.dis,List.toFinset_card_of_nodup s.hl,
    List.toFinset_card_of_nodup s.hr]

variable {Color : Type} {col : Fin k → Color}

theorem arrange (triangle : Triple col w n z a b) (fit : n+d ≤ k)
    {I H : Finset (Fin k)} (left : (I : Set (Fin k)) ⊆ first w n)
    (right : (H : Set (Fin k)) ⊆ second w n) :
    ∃ s : Split ((initial w (n+d)).erase z),
      normal s a b ∧ s.cells = I ∪ H ∧ Disjoint I H ∧
        s.l.length+s.r.length = n-(1+#(I ∪ H))+d := by
  obtain ⟨hz,ha,hb,za,zb,ab,_⟩ := triangle
  let J := (initial w (n+d)).erase z
  have inside {i} (hi : i ∈ I ∪ H) : (w i).val < 2*(n/8) := by
    rcases mem_union.mp hi with h|h
    · have hx : (w i).val < n/8 := left h
      omega
    · exact (right h).2
  have dis : Disjoint I H := by
    refine Finset.disjoint_left.mpr fun i h g => ?_
    exact (not_lt.mpr (right g).1) (left h)
  have inc : I ∪ H ⊆ J := by
    intro i hi
    have h := inside hi
    refine mem_erase.mpr ⟨fun e => ?_,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
    subst i
    exact (not_lt.mpr hz.1) h
  have pad {i} (hi : i ∈ rest w n) (ne : i ≠ z) : i ∈ J \ (I ∪ H) := by
    have hn := hi.2
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩,
      fun h => (not_lt.mpr hi.1) (inside h)⟩
  obtain ⟨s,norm,pads⟩ := divide sdiff_subset (pad ha za.symm) (pad hb zb.symm) ab
  refine ⟨s,norm,?_,dis,?_⟩
  · rw [Split.cells,pads,Finset.sdiff_sdiff_eq_self inc]
  · have hzn := hz.2
    have hz' : z ∈ initial w (n+d) := mem_filter.mpr ⟨mem_univ _,by omega⟩
    have count : #(I ∪ H) ≤ 2*(n/8) := by
      rw [← size w (j := 2*(n/8)) (by omega)]
      exact card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _,inside h⟩
    rw [total,pads,card_sdiff_of_subset inc]
    unfold J
    rw [card_erase_of_mem hz',size w fit]
    omega

end MRChecks.Indexing
#print axioms MRChecks.Indexing.arrange
