import Bridge.HaarFinitePrefixData

/-!
# Closed form of the next prescribed Frobenius target

A selected position completes at most one column. Before its own column
is complete the required matrix is zero. On completion it is the target
residue matrix times the product of the preceding variables of this column.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8000

namespace ECPoints.Conductor.HaarFinite

open Selmer.Difference ReadRing
open scoped Classical

variable {p : Nat.Primes} {d j l : ℕ}
    (P : Finset (Fin j × Fin l)) (q : Fin j × Fin l)

def oldColumn (q : Fin j × Fin l) : Finset (Fin j × Fin l) :=
  (graph (fun _ : Fin j => q.2)).erase q

theorem oldColumn_fresh : q ∉ oldColumn q := Finset.notMem_erase _ _

theorem oldColumn_card : (oldColumn q).card = j - 1 := by
  have hq : q ∈ graph (fun _ : Fin j => q.2) :=
    Finset.mem_image.mpr ⟨q.1, Finset.mem_univ _, rfl⟩
  rw [oldColumn, Finset.card_erase_of_mem hq, graph_card, Fintype.card_fin]

theorem columnCoeff_insert (v : ZMod p.val) (T : Finset (Fin j × Fin l)) (ht : q ∉ T) :
    columnCoeff v (insert q T) = if T = oldColumn q then v else 0 := by
  rw [columnCoeff, Finset.sum_eq_single q.2]
  · have hq : q ∈ graph (fun _ : Fin j => q.2) :=
      Finset.mem_image.mpr ⟨q.1, Finset.mem_univ _, rfl⟩
    have eq : insert q T = graph (fun _ : Fin j => q.2) ↔ T = oldColumn q := by
      constructor
      · intro h
        rw [oldColumn, ← h, Finset.erase_insert ht]
      · intro h
        rw [h, oldColumn, Finset.insert_erase hq]
    simp only [eq]
  · intro h _ hn
    apply ite_eq_right
    intro he
    have hq : q ∈ graph (fun _ : Fin j => h) := he ▸ Finset.mem_insert_self q T
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hq
    exact hn (congrArg Prod.snd hi)
  · simp

theorem stepCoeff_column (hq : q ∉ P) (v : ZMod p.val) (T : Finset (Fin j × Fin l)) :
    stepCoeff P q (columnCoeff v) T = if T = oldColumn q then
      (if oldColumn q ⊆ P then v else 0) else 0 := by
  by_cases ht : T ⊆ P
  · rw [stepCoeff, ite_eq_left ht, columnCoeff_insert q _ _ (fun h => hq (ht h))]
    by_cases he : T = oldColumn q
    · subst T
      simp [ht]
    · simp [he]
  · rw [stepCoeff, ite_eq_right ht]
    by_cases he : T = oldColumn q
    · subst T
      simp [ht]
    · simp [he]

/-- The single monomial occurring in the nonzero case. -/
def oldProduct (p : Nat.Primes) (q : Fin j × Fin l) : PrefixRing p j l :=
  ∏ i ∈ oldColumn q, variableAt (ZMod p.val) (Fin j × Fin l) (j - 1) i

theorem jetTarget_eq (hq : q ∉ P) (V : ResidualMatrix p d) :
    jetTarget P q V = if oldColumn q ⊆ P then
        oldProduct p q • V.map (algebraMap (ZMod p.val) (PrefixRing p j l))
      else 0 := by
  ext a b
  rw [jetTarget, Matrix.of_apply, polynomial, Finset.sum_eq_single (oldColumn q)]
  · rw [stepCoeff_column P q hq, ite_eq_left rfl, Matrix.ite_apply]
    split
    · rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, prefix_algebraMap]
      exact mul_comm _ _
    · rw [map_zero, zero_mul, Matrix.zero_apply]
  · intro T _ hT
    rw [stepCoeff_column P q hq, ite_eq_right hT, map_zero, zero_mul]
  · simp

theorem jetTarget_first_order (hj : j = 1) (hq : q ∉ P) (V : ResidualMatrix p d) :
    jetTarget P q V = V.map (algebraMap (ZMod p.val) (PrefixRing p j l)) := by
  have he : oldColumn q = ∅ := Finset.card_eq_zero.mp (by rw [oldColumn_card, hj])
  rw [jetTarget_eq P q hq, he, ite_eq_left (Finset.empty_subset _),
    oldProduct, he, Finset.prod_empty, one_smul]

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.oldColumn_card
#print axioms ECPoints.Conductor.HaarFinite.stepCoeff_column
#print axioms ECPoints.Conductor.HaarFinite.jetTarget_eq
#print axioms ECPoints.Conductor.HaarFinite.jetTarget_first_order
