import MRField.Models
import OAI.NumberTheory.ShaAV.Selmer.Finite
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Finiteness of the ordinary Kummer cocycle space

Use the exact sequence of point classes and Sha, then restore the
coboundaries. The use of finiteness of Sha is kept explicit.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical


namespace Ordinary
variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
  (K : Type) [Field K] [NumberField K] [Algebra k K] {n : ℕ}

theorem finite_sel (hSha : Finite (A.Sha K)) (hn : 0 < n) : Finite (A.Sel K n) := by
  have : AddGroup.FG (A.Point K) := Module.Finite.iff_addGroup_fg.mp (Models.finite_generation A K)
  let U := (nsmulAddMonoidHom (α := A.Point K) n).range
  have hU : U.FiniteIndex := AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg _ hn.ne'
  let f := A.pointSel K hn
  have h : U ≤ f.ker := by
    rintro _ ⟨Q,rfl⟩
    exact (A.pointSel_eq_zero K hn _).mpr ⟨Q,rfl⟩
  let g := QuotientAddGroup.lift U f h
  have hf : (Set.range g).Finite := Set.finite_range _
  refine (A.toSha K n).finite_iff_finite_ker_range.mpr ⟨?_,inferInstance⟩
  apply Set.finite_coe_iff.mpr
  apply hf.subset
  intro x hx
  obtain ⟨P,hP⟩ := (A.toSha_eq_zero K hn x).mp hx
  exact ⟨QuotientAddGroup.mk' U P,hP⟩

omit [NumberField K] in
theorem finite_boundaries (hn : 0 < n) : Finite (A.mkHn K n).ker := by
  let f : (A.mkHn K n).ker → A.Z K := fun z => z.val.val
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hf := (PowAPI.finite A (AlgebraicClosure K) hn).image (A.d K)
  have := hf.to_subtype
  refine Finite.of_injective (fun z => (⟨f z,?_⟩ : ↥((A.d K) '' {P | n • P = 0}))) ?_
  · obtain ⟨Q,hQ,e⟩ := (A.mkHn_eq_zero K n z.val).mp z.property
    exact ⟨Q,hQ,e⟩
  · intro x y e
    have he := congrArg Subtype.val e
    exact hi he

def selZ (n : ℕ) : AddSubgroup (A.Zn K n) := (A.Sel K n).comap (A.mkHn K n)

theorem finite_cocycles (hSha : Finite (A.Sha K)) (hn : 0 < n) :
    Finite (selZ A K n) := by
  have := finite_sel A K hSha hn
  have := finite_boundaries A K hn
  let f : selZ A K n →+ A.Sel K n :=
    ((A.mkHn K n).comp (selZ A K n).subtype).codRestrict _ (fun z => z.property)
  apply f.finite_iff_finite_ker_range.mpr
  refine ⟨?_,inferInstance⟩
  let g : f.ker → (A.mkHn K n).ker :=
    fun z => ⟨z.val.val,congrArg Subtype.val (show f z.val = 0 from z.property)⟩
  apply Finite.of_injective g
  intro x y h
  have he := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext he)

end Ordinary
end MRField
#print axioms MRField.Ordinary.finite_cocycles
