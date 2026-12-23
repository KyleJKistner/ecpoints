import MRChecks.Joint
import Mathlib.Data.Fintype.Pi

/-!
# Distinct tags and the ordered partitions of the remaining directions

A cell remembers one nonanchor option on a fixed set of directions.
A slot remembers only the choices in a subset. Options are tagged by
direction. We use sets of tags themselves as slot indices.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Directions

open Finset MRChecks.Inertia

variable {ι Label : Type} [DecidableEq ι] [DecidableEq Label]
abbrev Cell (S : Finset ι) (Label : Type) := ↥S → Label
abbrev Slot (ι Label : Type) := Finset (ι × Label)
abbrev Part (S : Finset ι) := ↥(S.powerset)

variable {S : Finset ι}

def cut (c : Cell S Label) (H : Finset ι) : Slot ι Label :=
  (S.attach.filter (fun i => i.val ∈ H)).image (fun i => (i.val, c i))

theorem mem (c : Cell S Label) (H : Finset ι) (i : ↥S) (a : Label) :
    (i.val,a) ∈ cut c H ↔ i.val ∈ H ∧ c i = a := by
  simp only [cut,mem_image,mem_filter,mem_attach,true_and,Prod.mk.injEq]
  constructor
  · rintro ⟨j,hj,e,h⟩
    obtain rfl := Subtype.ext e
    exact ⟨hj,h⟩
  · rintro ⟨hi,h⟩
    exact ⟨i,hi,rfl,h⟩

def left (c : Cell S Label) (H : Part S) := cut c H.val
def right (c : Cell S Label) (H : Part S) := cut c (S \ H.val)

theorem parts (S : Finset ι) (L : Type) [DecidableEq L] :
    Function.Injective (fun a : Cell S L × Part S =>
      (left a.1 a.2,right a.1 a.2)) := by
  rintro ⟨c,H⟩ ⟨d,K⟩ eq
  obtain ⟨e,f⟩ := Prod.mk.inj eq
  change cut c H.val = cut d K.val at e
  change cut c (S \ H.val) = cut d (S \ K.val) at f
  have same : H = K := by
    apply Subtype.ext
    ext i
    constructor
    · intro hi
      let j : ↥S := ⟨i,(mem_powerset.mp H.property) hi⟩
      have h := (mem c H.val j (c j)).mpr ⟨hi,rfl⟩
      rw [e,mem] at h
      exact h.1
    · intro hi
      let j : ↥S := ⟨i,(mem_powerset.mp K.property) hi⟩
      have h := (mem d K.val j (d j)).mpr ⟨hi,rfl⟩
      rw [← e,mem] at h
      exact h.1
  subst K
  suffices c = d by rw [this]
  funext i
  by_cases h : i.val ∈ H.val
  · have j := (mem d H.val i (d i)).mpr ⟨h,rfl⟩
    rw [← e,mem] at j
    exact j.2
  · have j := (mem d (S \ H.val) i (d i)).mpr ⟨mem_sdiff.mpr ⟨i.property,h⟩,rfl⟩
    rw [← f,mem] at j
    exact j.2

/-- The two lists use independent coordinates and each starts at one
of the normalized directions. -/
structure Split (J : Finset ι) where
  l : List ι
  r : List ι
  nl : l ≠ []
  nr : r ≠ []
  hl : l.Nodup
  hr : r.Nodup
  il : l.toFinset ⊆ J
  ir : r.toFinset ⊆ J
  dis : Disjoint l.toFinset r.toFinset

namespace Split
variable {J : Finset ι} (s : Split J)

def pads := s.l.toFinset ∪ s.r.toFinset
def cells := J \ s.pads
def sign := (-1:ℤ)^s.r.length
def exponent := (-1:ℤ)^(s.l.length + s.r.length)

def matchAt (a b : Cell s.pads Label) (i : ι) : ℤ :=
  if h : i ∈ s.pads then (if a ⟨i,h⟩ = b ⟨i,h⟩ then 1 else 0) else 0

theorem mult (a b : Cell s.pads Label) :
    (s.l.map (s.matchAt a b)).prod * (s.r.map (-s.matchAt a b)).prod =
      if a = b then s.sign else 0 := by
  rw [neg_prod]
  by_cases h : a = b
  · subst b
    have one (l : List ι) (u : ∀ i ∈ l, i ∈ s.pads) :
        (l.map (s.matchAt a a)).prod = 1 := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        have hi := u i (by simp)
        rw [List.map_cons,List.prod_cons,ih (fun j hj => u j (List.mem_cons_of_mem _ hj))]
        simp [matchAt,hi]
    rw [ite_eq_left rfl, one s.l (fun i hi => mem_union_left _ (List.mem_toFinset.mpr hi)),
        one s.r (fun i hi => mem_union_right _ (List.mem_toFinset.mpr hi)),one_mul,mul_one]
    rfl
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have m : s.matchAt a b i.val = 0 := by simp [matchAt,i.property,hi]
    have vanish (l : List ι) (h : i.val ∈ l.toFinset) : (l.map (s.matchAt a b)).prod = 0 := by
      apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨i.val,List.mem_toFinset.mp h,m⟩
    rcases mem_union.mp i.property with h|h
    · rw [vanish _ h,zero_mul]
    · rw [vanish _ h,mul_zero,mul_zero]

end Split
end MRChecks.Directions
#print axioms MRChecks.Directions.parts
#print axioms MRChecks.Directions.Split.mult
