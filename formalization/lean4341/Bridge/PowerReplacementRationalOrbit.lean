import Bridge.PowerReplacementRationalReverse

/-!
# One orbit of subgroups with a common intersection

A union of disjoint differences of conjugate subgroups uses just two
scalar fixed-field tests, even if the conjugates are numerous.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
namespace ECPoints.Exclusion.PrimeIdeals
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits hiding FinPlace
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open scoped Classical Topology

open Finset
variable {G : Type*} [Group G] {ι : Type*}

def star (K : Subgroup G) (P : ι → Subgroup G) (x : G) : Prop :=
  ∃ i, x ∈ P i ∧ x ∉ K

structure Orbit (K : Subgroup G) (P : ι → Subgroup G) : Prop where
  le : ∀ i, K ≤ P i
  unique : ∀ x i j, x ∉ K → x ∈ P i → x ∈ P j → i = j
  transitive : ∀ i j, ∃ a : G, P j = (P i).map (MulAut.conj a).toMonoidHom

variable [Fintype G] (A : G → ℝ) (ha : ∀ g a, A (a⁻¹ * g * a) = A g)

include ha in
theorem conjugate_total (P : Subgroup G) (a : G) :
    total A (P.map (MulAut.conj a).toMonoidHom) = total A P := by
  rw [total,total,sum_filter,sum_filter]
  symm
  refine Fintype.sum_equiv (MulAut.conj a).toEquiv _ _ fun g => ?_
  change (if g ∈ P then A g else 0) = if (MulAut.conj a).toMonoidHom g ∈
      P.map (MulAut.conj a).toMonoidHom then A (MulAut.conj a g) else 0
  rw [Subgroup.mem_map_iff_mem (MulAut.conj a).injective]
  have e := ha g a⁻¹
  simp only [inv_inv] at e
  rw [MulAut.conj_apply,e]

theorem difference_total (P K : Subgroup G) (le : K ≤ P) :
    ∑ g : G with g ∈ P ∧ g ∉ K, A g = total A P - total A K := by
  rw [eq_sub_iff_add_eq,total,total]
  have e : (univ.filter fun g : G => g ∈ P).filter (· ∈ K) = univ.filter (· ∈ K) := by
    ext g
    simp only [mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp (fun h => le h)
  have h := sum_filter_add_sum_filter_not (univ.filter fun g : G => g ∈ P) (· ∈ K) A
  rw [e,filter_filter,add_comm] at h
  exact h

variable {K : Subgroup G} {P : ι → Subgroup G} [Finite ι]

include ha in
theorem star_total (orb : Orbit K P) (i : ι) :
    ∑ g : G with star K P g, A g = Nat.card ι * (total A (P i) - total A K) := by
  let _ := Fintype.ofFinite ι
  let part (j : ι) := univ.filter fun g : G => g ∈ P j ∧ g ∉ K
  have e : univ.filter (star K P) = univ.biUnion part := by
    ext g
    simp only [mem_filter,mem_univ,true_and,mem_biUnion,part,star]
  have ds : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint part := by
    intro j _ k _ ne
    refine disjoint_left.mpr fun x hj hk => ne ?_
    obtain ⟨h,hx⟩ := (mem_filter.mp hj).2
    exact orb.unique x j k hx h (mem_filter.mp hk).2.1
  rw [e,sum_biUnion ds,Nat.card_eq_fintype_card,←card_univ,←nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro j _
  obtain ⟨a,he⟩ := orb.transitive i j
  exact (difference_total A _ _ (orb.le j)).trans
    (by rw [he,conjugate_total A ha])

include ha in
theorem complement_total (orb : Orbit K P) (i : ι) (U : Subgroup G)
    (hle : ∀ j, P j ≤ U) :
    ∑ g : G with (g ∈ U ∧ g ∉ K) ∧ ¬ star K P g, A g =
      total A U - Nat.card ι * total A (P i) + (Nat.card ι - 1 : ℝ) * total A K := by
  let s := univ.filter fun g : G => g ∈ U ∧ g ∉ K
  have e : s.filter (star K P) = univ.filter (star K P) := by
    ext g
    simp only [s,mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp (fun ⟨j,hj,hg⟩ => ⟨hle j hj,hg⟩)
  have h := sum_filter_add_sum_filter_not s (star K P) A
  rw [e,star_total A ha orb i] at h
  dsimp only [s] at h
  rw [filter_filter,difference_total A U K ((orb.le i).trans (hle i))] at h
  linarith

end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.conjugate_total
#print axioms ECPoints.Exclusion.PrimeIdeals.difference_total
#print axioms ECPoints.Exclusion.PrimeIdeals.star_total
#print axioms ECPoints.Exclusion.PrimeIdeals.complement_total
