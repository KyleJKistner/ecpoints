import Bridge.PowerReplacementRaw

/-!
# Conditioning on the exact set of effective positions

On a fixed set of successful positions the ordered row of retained
data is a full product of eligible primes, directions and effective
labels. The remaining factor is a separate product of rejected data.
The equivalence is also valid for empty strata.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions Selmer.Support

namespace ArrayData
variable (A : ArrayData E p d m) (D : Orientation)

variable (s : Finset (Fin m))

abbrev Accepted := ∀ i : ↥s, (A.panel i.val).X
abbrev Rejected := ∀ i : {j : Fin m // j ∉ s}, (A.panel i.val).Negative

def accept (x : A.On s) : A.Accepted s := fun i =>
  (A.panel i.val).pack (x.val i.val) (by rw [← A.mem_mask,x.property]; exact i.property)

def reject (x : A.On s) : A.Rejected s := fun i =>
  ⟨x.val i.val,by rw [← A.mem_mask,x.property]; exact i.property⟩

def merge (l : A.Accepted s) (r : A.Rejected s) : A.Raw := fun i =>
  if h : i ∈ s then (A.panel i).forget (l ⟨i,h⟩) else (r ⟨i,h⟩).val

theorem merge_left (l : A.Accepted s) (r : A.Rejected s) (i : ↥s) :
    A.merge s l r i.val = (A.panel i.val).forget (l i) := by
  rw [merge,dite_eq_left i.property]

theorem merge_right (l : A.Accepted s) (r : A.Rejected s) (i : {j : Fin m // j ∉ s}) :
    A.merge s l r i.val = (r i).val := by
  rw [merge,dite_eq_right i.property]

theorem mask_merge (l : A.Accepted s) (r : A.Rejected s) : A.mask (A.merge s l r) = s := by
  ext i
  rw [A.mem_mask]
  by_cases hi : i ∈ s
  · rw [A.merge_left s l r ⟨i,hi⟩]
    exact iff_of_true (l ⟨i,hi⟩).2.2.property hi
  · rw [A.merge_right s l r ⟨i,hi⟩]
    exact iff_of_false (r ⟨i,hi⟩).property hi

def partition : A.On s ≃ A.Accepted s × A.Rejected s where
  toFun x := (A.accept s x,A.reject s x)
  invFun y := ⟨A.merge s y.1 y.2,A.mask_merge s y.1 y.2⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · exact A.merge_left s (A.accept s x) (A.reject s x) ⟨i,hi⟩
    · exact A.merge_right s (A.accept s x) (A.reject s x) ⟨i,hi⟩
  right_inv y := by
    apply Prod.ext
    · funext i
      apply (A.panel i.val).forget_inj
      exact A.merge_left s y.1 y.2 i
    · funext i
      apply Subtype.ext
      exact A.merge_right s y.1 y.2 i

def disintegrate : A.On s ≃ Row (A.pick s).X × A.Rejected s :=
  (A.partition s).trans
    (Equiv.prodCongr (Equiv.piCongrLeft (fun i : ↥s => (A.panel i.val).X)
      (positions s)).symm (Equiv.refl _))

theorem disintegrate_fst (x : A.On s) : (A.disintegrate s x).1 = A.chosen s x := rfl

theorem count_on :
    Fintype.card (A.On s) =
      Fintype.card (Row (A.pick s).X) * Fintype.card (A.Rejected s) := by
  rw [Fintype.card_congr (A.disintegrate s),Fintype.card_prod]

end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.disintegrate
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.count_on
