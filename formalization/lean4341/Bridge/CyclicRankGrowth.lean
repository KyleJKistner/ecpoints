import Bridge.CyclicGeometric
import Bridge.SAVRankBound
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Quantitative comparison along a cyclic layer

The scaled relative projection writes a fixed multiple of each new point
as an old point plus a coordinate of a rational point on the twist.
Linear independence over the integers is preserved by scaling a whole
family, including when the ambient group has torsion.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400

namespace ECPoints.CyclicRank
open Function Module
open scoped Classical

section Algebra
variable {M N B A : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup B]
  [AddCommGroup A] [Module.Finite ℤ M] [Module.Finite ℤ B]

theorem finrank_mul_le (j : N →+ A) (hj : Injective j) (f : M →+ A)
    {k : ℕ} (hk : k ≠ 0) (h : ∀ x, k • j x ∈ f.range) :
    Module.finrank ℤ N ≤ Module.finrank ℤ M := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank (le_refl (Module.finrank ℤ N))
  choose w hw using fun i => h (v i)
  have hi : LinearIndependent ℤ w := by
    apply LinearIndependent.of_comp f.toIntLinearMap
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have hu : ∑ i, (g i * (k : ℤ)) • v i = 0 := by
      apply hj
      rw [map_sum,map_zero]
      have eq (i) : j ((g i * (k : ℤ)) • v i) = g i • f (w i) := by
        rw [map_zsmul,mul_smul,natCast_zsmul,hw]
      simp_rw [eq]
      exact hg
    exact (mul_eq_zero.mp ((Fintype.linearIndependent_iff.mp hv) _ hu i)).resolve_right
      (Int.natCast_ne_zero.mpr hk)
  simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank

theorem finrank_product (M B : Type) [AddCommGroup M] [AddCommGroup B]
    [Module.Finite ℤ M] [Module.Finite ℤ B] :
    Module.finrank ℤ (M × B) = Module.finrank ℤ M + Module.finrank ℤ B := by
  have eq := LinearMap.rank_eq_of_surjective
    (show Surjective (LinearMap.fst ℤ M B) from LinearMap.fst_surjective)
  rw [LinearMap.ker_fst,rank_range_of_injective _ LinearMap.inr_injective] at eq
  exact_mod_cast (show (↑(Module.finrank ℤ (M × B)) : Cardinal) =
      ↑(Module.finrank ℤ M) + ↑(Module.finrank ℤ B) by
    rw [finrank_eq_rank,finrank_eq_rank,finrank_eq_rank,eq])

theorem finrank_decomposition (j : N →+ A) (hj : Injective j) (f : M →+ A)
    (g : B →+ A) {k : ℕ} (hk : k ≠ 0) (h : ∀ x, ∃ y z, k • j x = f y + g z) :
    Module.finrank ℤ N ≤ Module.finrank ℤ M + Module.finrank ℤ B := by
  rw [← finrank_product]
  apply finrank_mul_le j hj (f.coprod g) hk
  intro x
  obtain ⟨y,z,he⟩ := h x
  exact ⟨(y,z),he.symm⟩

end Algebra

open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open ECPoints.Curve ECPoints.Reduction ECPoints.Global ECPoints.Global.NorthBridge.Signed
open ECPoints.RelativeTwist
open scoped Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (χ : Additive GQ →+ Layer p k) (D : RelativeVariety.Model E p k χ)

def coordinate : D.variety.Point ℚ →+ Tate.Geom E where
  toFun P := (D.globalPoints (D.variety.map (SAV.toClosure ℚ ℚ) P)).val 0
  map_zero' := by rw [map_zero,map_zero]; rfl
  map_add' P Q := by rw [map_add,map_add]; rfl

theorem descends (u : Tuples (Fibre p k) (Tate.Geom E))
    (hu : ∀ g, action (Fibre p k) (Tate.act E) χ g u = u) :
    ∃ P, coordinate E p k χ D P = u.val 0 := by
  let Q := D.globalPoints.symm u
  have he : D.globalPoints Q = u := D.globalPoints.apply_symm_apply _
  have hh (g : SAV.GK ℚ) : D.variety.act g Q = Q := by
    apply D.globalPoints.injective
    exact (D.global_action g Q).trans (by rw [he]; exact hu g)
  obtain ⟨P,hP⟩ := D.variety.descent Q hh
  refine ⟨P,?_⟩
  change (D.globalPoints (D.variety.map (SAV.toClosure ℚ ℚ) P)).val 0 = _
  rw [hP,he]

variable (K F : IntermediateField ℚ QB) [NumberField K]
  (top : ∀ g : GQ, g ∈ F.fixingSubgroup ↔ χ (.ofMul g) = 0)
  (old : ∀ g : GQ, g ∈ K.fixingSubgroup ↔ χ (.ofMul g) ∈ Fibre p k)
  (sur : Surjective χ)

include top old sur in
theorem rank_step_bound :
    Module.finrank ℤ ((variety E).Point F) ≤
      Module.finrank ℤ ((variety E).Point K) + Module.finrank ℤ (D.variety.Point ℚ) := by
  let : SAV.MW := SAV.mordellWeil
  have := SAV.MW.fg D.variety ℚ
  have : Module.Finite ℤ (Pt (spread E K)) := finite_generation E K
  rw [points_finrank,points_finrank]
  apply finrank_decomposition (into E F) (Pt.act_injective _) (into E K)
    (coordinate E p k χ D) (Fintype.card_ne_zero (α := Fibre p k))
  intro x
  have fix := (absolute_point_mem E F _).mp (show into E F x ∈ (into E F).range from ⟨x,rfl⟩)
  obtain ⟨u,t,hu,ht,he⟩ := relative_trace (Fibre p k) (Tate.act E) χ sur (into E F x)
    (fun g hg => fix g ((top g).mpr hg))
  obtain ⟨P,hP⟩ := descends E p k χ D _ hu
  obtain ⟨y,hy⟩ := (absolute_point_mem E K t).mpr (fun g hg => ht g ((old g).mp hg))
  exact ⟨y,P,by rw [hy,hP,he,add_sub_cancel]⟩

include top old sur in
theorem rank_growth (R : Coef.Model p.val (p.val ^ (k+1)))
    [Module R.A (D.variety.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)]
    [Module (ZMod p) ((D.variety.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) ⧸
        Adic.tangent R.C (D.variety.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val))] :
    Module.finrank ℤ ((variety E).Point F) ≤
      Module.finrank ℤ ((variety E).Point K) +
        Nat.totient (p.val ^ (k+1)) * Module.finrank (ZMod p)
          ((D.variety.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) ⧸
            Adic.tangent R.C (D.variety.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)) :=
  (rank_step_bound E p k χ D K F top old sur).trans
    (Nat.add_le_add_left (Characters.rank_bound p.val D.variety ℚ k R) _)

end ECPoints.CyclicRank

#print axioms ECPoints.CyclicRank.rank_step_bound
#print axioms ECPoints.CyclicRank.rank_growth
