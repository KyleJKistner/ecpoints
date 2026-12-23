
import MRField.Height
import MRField.Models
import MRChecks.Points
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Torsion in the union of the point groups

We take scheme points over the algebraic closure and embed them all
in one standard model over the complex numbers. The degree bound is
absolute after multiplying by the absolute degree of the ground field.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

namespace MRField
open SAV SAV.Descent Module
open OAI.NumberTheory.ShaFiniteness

abbrev Ext (k : Type) [Field k] := IntermediateField k (AlgebraicClosure k)

variable {k : Type} [Field k] (A : AbVar k)

abbrev Geom := A.Point (AlgebraicClosure k)

def ptsAt (L : Ext k) : AddSubgroup (Geom A) := (A.map L.val).range
def basePoints : AddSubgroup (Geom A) := (A.map (toClosure k k)).range

namespace Bound
variable [NumberField k]

theorem absolute [Algebra k ℂ] (L : Ext k) [FiniteDimensional k L]
    (j : L →ₐ[k] ℂ) :
    finrank ℚ (image j) = finrank ℚ k * finrank k L := by
  let _ : NumberField L := NumberField.of_module_finite k L
  let e : L ≃+* (image j) := (AlgEquiv.ofInjective j j.injective).toRingEquiv
  exact e.toRatAlgEquiv.toLinearEquiv.finrank_eq.symm.trans
    (Module.finrank_mul_finrank ℚ k L).symm

theorem realize [Algebra k ℂ] (i : AlgebraicClosure k →ₐ[k] ℂ)
    (X : AV) (d : X.Defined (ground i)) (e : A.Point ℂ ≃+ X)
    (eq : ∀ g z, e ((ambient A (base i)).act g z) = (X.auto d).act g (e z))
    (L : Ext k) [FiniteDimensional k L] {x : Geom A} (hx : x ∈ ptsAt A L) :
    Height.Small X.toPV (finrank ℚ k * finrank k L) (e (A.map i x)) := by
  let _ : NumberField L := NumberField.of_module_finite k L
  let j := i.comp L.val
  refine ⟨image j, inferInstance, (absolute L j).le, ?_⟩
  have inc : ground i ≤ image j := by
    rintro _ ⟨z,rfl⟩
    exact ⟨algebraMap k L z, rfl⟩
  apply (X.auto_defined_of_le d inc).mp
  intro g hg
  rw [← eq]
  apply congrArg e
  obtain ⟨y,rfl⟩ := hx
  rw [← A.map_comp]
  exact (ambient_descent A j _).mpr ⟨y,rfl⟩ ⟨g.val,hg⟩

theorem torsion_finite (m : ℕ) :
    {x : Geom A | (∃ L : Ext k, FiniteDimensional k L ∧ finrank k L ≤ m ∧ x ∈ ptsAt A L)
      ∧ MRChecks.Points.torsion x}.Finite := by
  let _ := Models.standard
  obtain ⟨_,⟨i⟩⟩ := exists_embedding k k
  obtain ⟨X, d, e, he⟩ := model A (base i)
  obtain ⟨Y, _, h, a, ha⟩ := (ambient A (base i)).via_standard X d e he
  let _ := h.algebraic
  let f := a.toAddMonoidHom.comp (A.map i)
  have inj : Function.Injective f := a.injective.comp (A.map_injective i)
  apply ((Height.torsion Y (finrank ℚ k * m)).preimage inj.injOn).subset
  rintro x ⟨⟨L, _, hm, hx⟩, n, hn, hz⟩
  obtain ⟨K, hK, hk, hr⟩ := realize A i Y h a ha L hx
  refine ⟨⟨K, hK, hk.trans (Nat.mul_le_mul_left _ hm), hr⟩, ?_⟩
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  exact ⟨n,hn,(map_nsmul f n x).symm.trans ((congrArg f hz).trans (map_zero f))⟩

end Bound
end MRField
#print axioms MRField.Bound.torsion_finite
