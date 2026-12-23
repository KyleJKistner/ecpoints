import MRChecks.Local
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Module.BigOperators

/-!
# Multiplication by marked square-zero variables in the pairing

If a requested alternative is absent its shift coefficient is zero.
The dual coefficient has the opposite sign.
-/

noncomputable section
set_option autoImplicit false
namespace MRChecks.TopShift

open Finset MRChecks.Local
variable {ι V W K : Type} [DecidableEq ι] [AddCommGroup V] [AddCommGroup W] [AddCommGroup K]

def shift (i : ι) (c : ℤ) (X : Finset ι → V) (H : Finset ι) :=
  if i ∈ H then c • X (H.erase i) else 0

theorem left (B : V →+ W →+ K) (J : Finset ι) (i : ι) (hi : i ∈ J)
    (c : ℤ) (X : Finset ι → V) (Y : Finset ι → W) :
    top B J (shift i c X) Y = c • top B (J.erase i) X Y := by
  let S := J.erase i
  have h : i ∉ S := notMem_erase _ _
  have eq : J = insert i S := (insert_erase hi).symm
  change top B J (shift i c X) Y = c • top B S X Y
  rw [eq]
  unfold top
  rw [sum_powerset_insert h, ← sum_add_distrib, smul_sum]
  refine sum_congr rfl fun H hH => ?_
  have hm := notMem_mono (mem_powerset.mp hH) h
  have e : insert i S \ insert i H = S \ H := by
    ext z
    by_cases hz : z = i
    · subst z; simp [h]
    · simp [hz]
  simp [shift,hm,e,map_zsmul]

theorem right (B : V →+ W →+ K) (J : Finset ι) (i : ι) (hi : i ∈ J)
    (c : ℤ) (X : Finset ι → V) (Y : Finset ι → W) :
    top B J X (shift i c Y) = c • top B (J.erase i) X Y := by
  let S := J.erase i
  have h : i ∉ S := notMem_erase _ _
  have eq : J = insert i S := (insert_erase hi).symm
  change top B J X (shift i c Y) = c • top B S X Y
  rw [eq]
  unfold top
  rw [sum_powerset_insert h, ← sum_add_distrib, smul_sum]
  refine sum_congr rfl fun H hH => ?_
  have hm := notMem_mono (mem_powerset.mp hH) h
  have e : (insert i S \ H).erase i = S \ H := by
    ext z
    by_cases hz : z = i
    · subst z; simp [h]
    · simp [hz]
  simp [shift,hm,e,map_zsmul]

def shifts (c : ι → ℤ) : List ι → (Finset ι → V) → Finset ι → V
  | [], X => X
  | i::l, X => shift i (c i) (shifts c l X)

theorem general {A : Type} [AddCommGroup A] (pair : Finset ι → (Finset ι → A) → K)
    (op : ∀ I i, i ∈ I → ∀ c X, pair I (shift i c X) = c • pair (I.erase i) X)
    (c : ι → ℤ) (l : List ι) (J : Finset ι) (X : Finset ι → A)
    (nd : l.Nodup) (incl : l.toFinset ⊆ J) :
    pair J (shifts c l X) = (l.map c).prod • pair (J \ l.toFinset) X := by
  induction l generalizing J with
  | nil => simp [shifts]
  | cons i l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons] at incl
    obtain ⟨hi,sub⟩ := Finset.insert_subset_iff.mp incl
    have sub' : l.toFinset ⊆ J.erase i := by
      intro a ha
      exact mem_erase.mpr ⟨fun e => hn (e ▸ List.mem_toFinset.mp ha),sub ha⟩
    have e : J.erase i \ l.toFinset = J \ insert i l.toFinset := by
      ext j; simp; tauto
    rw [shifts, op _ _ hi, ih _ hd sub', e, List.toFinset_cons,List.map_cons,List.prod_cons,
      mul_smul]

theorem paired (B : V →+ W →+ K) (J : Finset ι) (X : Finset ι → V) (Y : Finset ι → W)
    (c d : ι → ℤ) (l r : List ι) (hl : l.Nodup) (hr : r.Nodup)
    (sub : l.toFinset ⊆ J) (sub' : r.toFinset ⊆ J \ l.toFinset) :
    top B J (shifts c l X) (shifts d r Y) =
      ((l.map c).prod * (r.map d).prod) • top B (J \ (l.toFinset ∪ r.toFinset)) X Y := by
  have a := general (fun I u => top B I u (shifts d r Y))
    (fun I i hi z u => left B I i hi z u _) c l J X hl sub
  have b := general (fun I v => top B I X v)
    (fun I i hi z v => right B I i hi z _ v) d r _ Y hr sub'
  have e : (J \ l.toFinset) \ r.toFinset = J \ (l.toFinset ∪ r.toFinset) := by
    ext j; simp; tauto
  rw [a,b,e,mul_smul]

end MRChecks.TopShift
#print axioms MRChecks.TopShift.paired
