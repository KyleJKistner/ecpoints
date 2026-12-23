import MRChecks.Interpolation

/-!
# Unweighted alternating differences on arbitrary faces

B is the set of variables already switched on. S is the disjoint set
being varied. No choice of a linear order of the variables is needed.
-/

noncomputable section
set_option autoImplicit false
namespace MRChecks.Raw

open Finset

variable {ι M : Type} [DecidableEq ι] [AddCommGroup M]
    (X : Finset ι → M) (B S : Finset ι)

def diff : M :=
  ∑ T ∈ S.powerset, ((-1:ℤ)^(#S-#T)) • X (B ∪ T)

theorem empty_diff : diff X B ∅ = X B := by simp [diff]

theorem step (i : ι) (hi : i ∉ S) :
    diff X B (insert i S) = diff X (insert i B) S - diff X B S := by
  unfold diff
  rw [sum_powerset_insert hi, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun T hT => ?_
  have sub := mem_powerset.mp hT
  have le := card_le_card sub
  rw [card_insert_of_notMem hi, card_insert_of_notMem (notMem_mono sub hi),
    Nat.add_sub_add_right, show #S + 1 - #T = #S - #T + 1 by omega, pow_succ, mul_neg_one,
    neg_smul, insert_union, union_insert]
  abel

theorem reconstruct (hd : Disjoint B S) :
    ∑ H ∈ S.powerset, diff X B H = X (B ∪ S) := by
  induction S using Finset.induction_on generalizing B with
  | empty => simp [empty_diff]
  | @insert i S hi ih =>
    rw [sum_powerset_insert hi, ← sum_add_distrib, union_insert, ← insert_union]
    have h' : Disjoint (insert i B) S :=
      Finset.disjoint_insert_left.mpr ⟨hi,(Finset.disjoint_insert_right.mp hd).2⟩
    rw [← ih (insert i B) h']
    refine sum_congr rfl fun T hT => ?_
    rw [step X B T i (notMem_mono (mem_powerset.mp hT) hi)]
    abel

/-- A submodule condition on all vertices survives every difference. -/
theorem preserves {R : Type} [CommRing R] [Module R M]
    (L : Submodule R M) (h : ∀ T ⊆ S, X (B ∪ T) ∈ L) : diff X B S ∈ L := by
  unfold diff
  exact L.sum_mem fun T ht => L.toAddSubgroup.zsmul_mem (h T (mem_powerset.mp ht)) _

/-- If all second mixed differences of the measured values lie in a
submodule, the same precision holds in every higher order. -/
theorem detected {R V : Type} [CommRing R] [Module R M] [AddCommGroup V] [Module R V]
    (D : Finset ι) (test : M →ₗ[R] V) (L : Submodule R V)
    (h2 : ∀ A U : Finset ι, A ∪ U ⊆ D → Disjoint A U → #U = 2 → test (diff X A U) ∈ L)
    (inc : B ∪ S ⊆ D) (dis : Disjoint B S) (many : 2 ≤ #S) :
    test (diff X B S) ∈ L := by
  induction S using Finset.induction_on generalizing B with
  | empty => simp at many
  | @insert i S hi ih =>
    by_cases h : #(insert i S) = 2
    · exact h2 B _ inc dis h
    rw [card_insert_of_notMem hi] at h many
    have n : 2 ≤ #S := by omega
    rw [union_insert] at inc
    have dis' := (Finset.disjoint_insert_right.mp dis).2
    rw [step _ _ _ _ hi,map_sub]
    exact L.sub_mem
      (ih (insert i B) (by rw [insert_union]; exact inc)
        (Finset.disjoint_insert_left.mpr ⟨hi,dis'⟩) n)
      (ih B ((Finset.subset_insert i _).trans inc) dis' n)

end MRChecks.Raw
#print axioms MRChecks.Raw.reconstruct
#print axioms MRChecks.Raw.detected
