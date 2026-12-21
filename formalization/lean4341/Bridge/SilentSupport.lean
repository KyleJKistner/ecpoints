import Bridge.SilentExample

/-!
# Exact support of the bias

Suppose E has full mod-three image. Enlarge any label set B to a set C
containing the discriminant support, with explicit exponents u modulo cubes.
Then the intersection for B is cubic exactly when B contains each prime
whose exponent is nonzero modulo three. Every other case is disjoint.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix IntermediateField Selmer
open scoped MatrixGroups Matrix
open ECPoints.SilentThree
namespace ECPoints.Curve.Record.Kummer.Resolvent
set_option synthInstance.maxSize 4096
open scoped Classical


section Criteria

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (n k : ℕ)
    (B C : Finset Nat.Primes) (u : C → ℕ)

def singleLabel (i : C) : A3 (k+1) C := fun j =>
  if j = i then rootsOfUnity.mkOfPowEq _ (primitive_zeta (NeZero.ne _)).pow_eq_one else 1

theorem singleLabel_test (i : C) :
    disc k C u (singleLabel k C i) = 1 ↔ 3 ∣ u i := by
  rw [← Units.val_inj,Units.val_one]
  change ((∏ j, (singleLabel k C i j).val ^ (3^k * u j) : QBˣ) : QB) = 1 ↔ _
  rw [Finset.prod_eq_single i]
  · rw [Units.val_pow_eq_pow_val,singleLabel,ite_eq_left rfl]
    change zeta (3^(k+1)) ^ (3^k * u i) = 1 ↔ _
    rw [(primitive_zeta (NeZero.ne _)).pow_eq_one_iff_dvd,pow_succ,
      Nat.mul_dvd_mul_iff_left (by positivity)]
  · intro j _ hj
    rw [singleLabel,ite_eq_right hj,Subgroup.coe_one,one_pow]
  · intro hi
    exact False.elim (hi (Finset.mem_univ _))

theorem labels_fix (hk : k+1 ≤ n+1) (g : BaseGal three n) :
    g.val ∈ (radicals three n (k+1) B).fixingSubgroup ↔
      labels three n (k+1) hk B g = 1 := by
  rw [← MonoidHom.mem_ker,labels_ker,Subgroup.mem_subgroupOf]

theorem restrict_labels (hk : k+1 ≤ n+1) (g : BaseGal three n)
    (i : B) (j : C) (he : i.val = j.val) :
    labels three n (k+1) hk B g i = labels three n (k+1) hk C g j := by
  apply Subtype.ext
  apply Units.ext
  rw [labels_apply,labels_apply,he]

theorem w_mem_iff (hs : Supported E C u) (hk : k+1 ≤ n+1) (hle : B ⊆ C) :
    w E ∈ radicals three n (k+1) B ↔ ∀ i : C, ¬ 3 ∣ u i → i.val ∈ B := by
  constructor
  · intro hw i hi
    by_contra hn
    obtain ⟨g,hg⟩ := labels_onto three n (k+1) hk C le_rfl (singleLabel k C i)
    have hgB : g.val ∈ (radicals three n (k+1) B).fixingSubgroup := by
      apply (labels_fix n k B hk g).mpr
      funext j
      let l : C := ⟨j.val,hle j.property⟩
      have hne : l ≠ i := fun h => hn ((congrArg Subtype.val h) ▸ j.property)
      rw [restrict_labels n k B C hk g j l rfl,hg,singleLabel,ite_eq_right hne]
      rfl
    apply hi
    rw [← singleLabel_test k C u i,← hg,disc_fixed E n k C u hs hk g]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hgB _ hw
  · intro hh
    rw [← InfiniteGalois.fixedField_fixingSubgroup (radicals three n (k+1) B)]
    apply (mem_fixedField_iff _ _).mpr
    intro g hg
    let g' : BaseGal three n := ⟨g,(fixingSubgroup_le (radicals_le _ _ _ _)) hg⟩
    apply (disc_fixed E n k C u hs hk g').mp
    have hgB := (labels_fix n k B hk g').mp hg
    rw [← map_one (disc k C u)]
    apply disc_invariant
    intro i hi
    let j : B := ⟨i.val,hh i hi⟩
    rw [← restrict_labels n k B C hk g' j i rfl,hgB]
    rfl


theorem radicals_mono (hle : B ⊆ C) :
    radicals three n (k+1) B ≤ radicals three n (k+1) C := by
  apply sup_le_sup_left
  apply IntermediateField.adjoin.mono
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i.val,hle i.property⟩,rfl⟩

variable (hf : Function.Surjective (residual E three).asGroupHom)
    (hs : Supported E C u) (hk : k+1 ≤ n+1) (hle : B ⊆ C)

include hf hs hk hle in
theorem common_nontrivial_iff :
    common E three n (k+1) B ≠ cut (level three n) ↔
      ∀ i : C, ¬ 3 ∣ u i → i.val ∈ B := by
  rw [← w_mem_iff E n k B C u hs hk hle]
  constructor
  · intro h
    have hB := ((field_choices E n (k+1) B hk hf).resolve_left h).1
    have hC := degree_three E n k C u hf hs hk
    have hm : common E three n (k+1) B ≤ common E three n (k+1) C :=
      inf_le_inf_left _ (radicals_mono n k B C hle)
    let _ : FiniteDimensional ℚ (common E three n (k+1) C) := by
      rw [common_exact E n k C u hf hs hk]
      let _ := (cut_galois _ (level_lc three n)).1
      exact root_finite _ _
    have he : common E three n (k+1) B = common E three n (k+1) C := by
      apply IntermediateField.eq_of_le_of_finrank_eq hm
      rw [← over_mul (common_le E three n (k+1) B),
        ← over_mul (common_le E three n (k+1) C),hB,hC]
    have hw := w_common E n k C u hs
    rw [← he] at hw
    exact hw.2
  · intro hw he
    have hw' : w E ∈ common E three n (k+1) B := ⟨(w_common E n k C u hs).1,hw⟩
    exact w_not_mem E n hf (he ▸ hw')

include hf hs hk hle in
theorem common_trivial_iff :
    common E three n (k+1) B = cut (level three n) ↔
      ∃ i : C, ¬ 3 ∣ u i ∧ i.val ∉ B := by
  rw [← not_iff_not,← ne_eq,common_nontrivial_iff E n k B C u hf hs hk hle]
  push Not
  rfl

include hf hs hle in
theorem flat_if_omitted (hk : k+1 ≤ n+1)
    (hm : ∃ i : C, ¬ 3 ∣ u i ∧ i.val ∉ B) :
    primeLaw E n (k+1) B hk = flat (A3 (k+1) B) := by
  let _ := Fintype.ofFinite (rootsOfUnity (3^(k+1)) QB)
  exact silent_disjoint E n (k+1) B hk hf
    ((common_trivial_iff E n k B C u hf hs hk hle).mpr hm) 0

end Criteria

namespace Example37

theorem flat_without_37 (n k : ℕ) (B : Finset Nat.Primes) (hk : k+1 ≤ n+1)
    (hB : q ∉ B) : primeLaw E n (k+1) B hk = flat (A3 (k+1) B) := by
  let C := insert q B
  have hq : q ∈ C := Finset.mem_insert_self _ _
  apply flat_if_omitted E n k B C _ onto (support C hq) (Finset.subset_insert _ _) hk
  refine ⟨⟨q,hq⟩,?_,hB⟩
  change ¬ 3 ∣ (37 : ℕ).factorization 37
  rw [(by decide : Nat.Prime 37).factorization_self]
  decide

end Example37

#print axioms w_mem_iff
#print axioms common_nontrivial_iff
#print axioms common_trivial_iff
#print axioms flat_if_omitted
#print axioms Example37.flat_without_37

end ECPoints.Curve.Record.Kummer.Resolvent
