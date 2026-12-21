import ECPoints.QuarticAvoid

/-!
# Infinitely many ℚ-isomorphism classes of the rank-gaining quartics
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ECPoints.Lines
open Polynomial

/-- The equivalence relation on parameters is precisely field isomorphism. -/
def sameField : Setoid ℤ where
  r a b := Nonempty ((pencil a).K ≃ₐ[ℚ] (pencil b).K)
  iseqv := ⟨fun _ => ⟨AlgEquiv.refl⟩,
    fun {_ _} ⟨e⟩ => ⟨e.symm⟩,fun {_ _ _} ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

theorem avoid_list {I : Type} [Fintype I] (L : I → Line) :
    ∃ a : ℤ, ∀ i : I, IsEmpty ((pencil a).K →ₐ[ℚ] (L i).K) := by
  classical
  let P := ∏ i, (L i).poly ℚ
  let S := P.SplittingField
  have nz : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (L i).irreducible.ne_zero)
  obtain ⟨a,h⟩ := escape S
  refine ⟨a,fun i => ⟨fun j => ?_⟩⟩
  have dv : (L i).poly ℚ ∣ P :=
    Finset.dvd_prod_of_mem (fun k => (L k).poly ℚ) (Finset.mem_univ i)
  have sp := splits_of_splits_of_dvd _ nz (IsSplittingField.splits S P) dv
  have dn : ((L i).poly ℚ).degree ≠ 0 :=
    ne_of_gt (natDegree_pos_iff_degree_pos.mp (by rw [Line.degree]; decide))
  let r := rootOfSplits _ sp dn
  have hr : aeval r ((L i).poly ℚ) = 0 := map_rootOfSplits _ sp dn
  exact h.false ((AdjoinRoot.liftHom _ r hr).comp j)

/-- The pencil alone gives infinitely many nonisomorphic fields. -/
theorem infinitely_many : Infinite (Quotient sameField) := by
  classical
  rw [← not_finite_iff_infinite]
  intro hf
  letI := Fintype.ofFinite (Quotient sameField)
  obtain ⟨a,h⟩ := avoid_list (fun i : Quotient sameField => pencil i.out)
  let b := Quotient.mk sameField a
  have he : Nonempty ((pencil a).K ≃ₐ[ℚ] (pencil b.out).K) :=
    Quotient.exact (Quotient.out_eq b).symm
  obtain ⟨e⟩ := he
  exact (h b).false e.toAlgHom

end ECPoints.Lines
#print axioms ECPoints.Lines.infinitely_many
