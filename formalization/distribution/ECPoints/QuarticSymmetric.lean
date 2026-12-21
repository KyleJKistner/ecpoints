import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AdjoinRoot

/-!
# An S₄ criterion for quartics with two different local behaviours

If a quartic root field contains only one root, the three other roots
give an irreducible cubic. Two different roots but no full splitting
in an auxiliary extension rule out a splitting field of relative degree 3.
No explicit factorization theorem for primes of number fields is needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ECPoints.Symmetric
open Polynomial Module

theorem six {K S L : Type} [Field K] [Field S] [Field L] [Algebra K S] [Algebra K L]
    [FiniteDimensional K S] {g : K[X]} (hg : Irreducible g) (hd : g.natDegree = 3)
    (hs : g.Splits (algebraMap K S)) {b : L} (hb : aeval b g = 0)
    (hno : ∀ _ : S →ₐ[K] L, False) : 6 ≤ finrank K S := by
  have dn : g.degree ≠ 0 := ne_of_gt (natDegree_pos_iff_degree_pos.mp (by omega))
  letI : Fact (Irreducible g) := ⟨hg⟩
  let r := rootOfSplits _ hs dn
  have hr : aeval r g = 0 := map_rootOfSplits _ hs dn
  let i := AdjoinRoot.liftHom g r hr
  let j := AdjoinRoot.liftHom g b hb
  letI : Algebra (AdjoinRoot g) S := i.toRingHom.toAlgebra
  letI : IsScalarTower K (AdjoinRoot g) S :=
    IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  letI : FiniteDimensional K (AdjoinRoot g) :=
    FiniteDimensional.of_fintype_basis (AdjoinRoot.powerBasis hg.ne_zero).basis
  letI : FiniteDimensional (AdjoinRoot g) S := FiniteDimensional.right K _ _
  have dg : finrank K (AdjoinRoot g) = 3 := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hg.ne_zero), AdjoinRoot.powerBasis_dim,hd]
  have tower := finrank_mul_finrank K (AdjoinRoot g) S
  rw [dg] at tower
  have pos : 0 < finrank (AdjoinRoot g) S := finrank_pos
  by_contra! h
  have eq : finrank K (AdjoinRoot g) = finrank K S := by omega
  have onto : Function.Surjective i :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := i.toLinearMap) eq).mp i.injective
  exact hno (j.comp (AlgEquiv.ofBijective i ⟨i.injective,onto⟩).symm.toAlgHom)

theorem divide {K : Type} [Field K] {p : ℚ[X]} (hp : Irreducible p)
    (hd : p.natDegree = 4) {a : K} [Algebra ℚ K] (ha : aeval a p = 0)
    (hu : ∀ x : K, aeval x p = 0 → x = a) :
    ∃ g : K[X], (X-C a)*g = p.map (algebraMap ℚ K) ∧
      Irreducible g ∧ g.natDegree = 3 := by
  let P := p.map (algebraMap ℚ K)
  let g := P /ₘ (X-C a)
  have fac : (X-C a)*g = P := mul_divByMonic_eq_iff_isRoot.mpr
    (by unfold P; rw [IsRoot.def,eval_map]; exact ha)
  have d : P.natDegree = 4 := by unfold P; rw [natDegree_map,hd]
  have nz : (X-C a)*g ≠ 0 := by
    rw [fac]; intro e; rw [e,natDegree_zero] at d; contradiction
  have dg : g.natDegree = 3 := by
    rw [← fac,natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),
      natDegree_X_sub_C] at d
    omega
  refine ⟨g,fac,?_,dg⟩
  apply irreducible_of_degree_le_three_of_not_isRoot (by simp [dg])
  intro x hx
  have hxa : x = a := by
    apply hu
    rw [aeval_def,eval₂_eq_eval_map]
    change P.eval x = 0
    rw [← fac,eval_mul,IsRoot.def.mp hx,mul_zero]
  subst x
  have hs : Squarefree P := hp.separable.map.squarefree
  apply not_isUnit_X_sub_C a
  apply hs
  rw [← fac]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr hx)

theorem lower {K S L : Type} [Field K] [Field S] [Field L]
    [Algebra ℚ K] [Algebra ℚ S] [Algebra ℚ L]
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ S] {p : ℚ[X]} (hp : Irreducible p)
    (hd : p.natDegree = 4) {a : K} (ha : aeval a p = 0)
    (hu : ∀ x : K, aeval x p = 0 → x = a) (df : finrank ℚ K = 4)
    (i : K →ₐ[ℚ] S) (hs : p.Splits (algebraMap ℚ S))
    (j : K →ₐ[ℚ] L) {b : L} (hr : aeval b p = 0) (hb : b ≠ j a)
    (hno : ¬ p.Splits (algebraMap ℚ L)) : 24 ≤ finrank ℚ S := by
  letI : Algebra K S := i.toRingHom.toAlgebra
  letI : Algebra K L := j.toRingHom.toAlgebra
  letI : IsScalarTower ℚ K S :=
    IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  letI : IsScalarTower ℚ K L :=
    IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  letI : FiniteDimensional K S := FiniteDimensional.right ℚ _ _
  obtain ⟨g,fac,hg,dg⟩ := divide hp hd ha hu
  have sp : g.Splits (algebraMap K S) := by
    apply splits_of_splits_of_dvd _ (f := p.map (algebraMap ℚ K))
    · exact (map_ne_zero hp.ne_zero)
    · rwa [splits_map_iff,← IsScalarTower.algebraMap_eq]
    · rw [← fac]; exact dvd_mul_left _ _
  have hr' : aeval b g = 0 := by
    have H : ((X-C a)*g).eval₂ (algebraMap K L) b = 0 := by
      rw [fac,eval₂_map,← IsScalarTower.algebraMap_eq]
      exact hr
    rw [eval₂_mul,eval₂_sub,eval₂_X,eval₂_C] at H
    exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr hb)
  have hno' (f : S →ₐ[K] L) : False := by
    apply hno
    have hh := splits_comp_of_splits _ (f.restrictScalars ℚ).toRingHom hs
    have hc : (f.restrictScalars ℚ).toRingHom.comp (algebraMap ℚ S) = algebraMap ℚ L :=
      RingHom.ext (fun x => (f.restrictScalars ℚ).commutes x)
    rwa [hc] at hh
  have ge := six hg dg sp hr' hno'
  rw [← finrank_mul_finrank ℚ K S,df]
  omega

theorem symmetric {p : ℚ[X]} (hp : Irreducible p) (hd : p.natDegree = 4)
    (h : 24 ≤ finrank ℚ p.SplittingField) :
    letI : Fact (p.Splits (algebraMap ℚ p.SplittingField)) :=
      ⟨IsSplittingField.splits _ _⟩
    Function.Bijective (Gal.galActionHom p p.SplittingField) := by
  classical
  letI : Fact (p.Splits (algebraMap ℚ p.SplittingField)) :=
    ⟨IsSplittingField.splits _ _⟩
  have inj := Gal.galActionHom_injective p p.SplittingField
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨inj,le_antisymm (Fintype.card_le_of_injective _ inj) ?_⟩
  rw [Fintype.card_perm,card_rootSet_eq_natDegree hp.separable (IsSplittingField.splits _ _),
    hd,Gal.card_of_separable hp.separable]
  exact h

end ECPoints.Symmetric
#print axioms ECPoints.Symmetric.lower
#print axioms ECPoints.Symmetric.symmetric
