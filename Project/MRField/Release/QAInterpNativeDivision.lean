import MRField.Release.QAInterpPanelData
import MRField.Release.QACornerPanel

/-! Division after a scaled left inverse recovers the original realization.
The base action also agrees. This uses only equivariance on the image. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 8400
namespace QAInterp.Cut
open MRField Orbit SAV MRChecks.Power MRChecks.Interpolation Finset
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {p t m l M h e : ℕ} [hp : Fact p.Prime]
    {F : Grid k p m t l M} {u v : Fin l → Fin M} {b : Bool}
    {V U : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    [AddCommGroup U] [Module (Coeff.O p t) U]
    {ρ : GK k →* Module.End (Coeff.O p t) V}
    {x : Finset (Fin l) → GK k → V} {c : V}
    {j : Fin l} {J : Finset (Fin l)} {C : Cut F u v b ρ x c j J}
    {inc : U →ₗ[Coeff.O p t] V}
    {ρ' : GK k →* Module.End (Coeff.O p t) U}
    {Z : QACorner.Facets (Coeff.pi p t) j J (GK k) U}
    (R : C.Realizes inc ρ' h Z) (proj : V →ₗ[Coeff.O p t] U)
    (ret : ∀ y, proj (inc y) = Coeff.pi p t ^ e • y)
local notation "π" => Coeff.pi p t
local notation "D" => insert j J

namespace Realizes
include R ret

theorem native_coeff (g : GK k) (I : Finset (Fin l)) (hi : I ⊆ D) :
    proj (C.facets.raw g I) = π^(e+h) • Z.raw g I := by
  change proj (C.raw g I) = _
  rw [R.coeff g I hi,map_smul,ret,smul_comm,pow_add π,mul_smul]

theorem native_integral (g : GK k) (I : Finset (Fin l)) (hi : I ⊂ D) :
    proj (C.facets.raw g I) ∈ multiples π (e+h) U :=
  ⟨Z.raw g I,R.native_coeff proj ret g I (Finset.ssubset_iff_subset_ne.mp hi).1⟩

variable (d : QACorner.Facets.Division C.facets proj (e+h))

theorem native_base (stable : ∀ g y, inc (ρ' g y) = ρ g (inc y)) :
    d.base = Z.base := by
  funext g
  apply LinearMap.ext
  intro y
  apply d.reg e
  have eq : C.facets.base g (inc y) = inc (Z.base g y) := by
    rw [R.base_eq]
    change base F u v (actSign p t b) ρ ∅ g (inc y) = _
    simp only [base,LinearMap.smul_apply,map_smul,stable]
  exact ((map_smul (d.base g) _ _).symm.trans
    (congrArg (d.base g) (ret y).symm)).trans
      ((d.equiv g (inc y)).symm.trans ((congrArg proj eq).trans (ret _)))

theorem native_raw : d.facets.raw = Z.raw := by
  funext g I
  by_cases hi : I ⊂ D
  · exact d.reg (e+h) ((d.coefficient_spec g hi).trans
      (R.native_coeff proj ret g I (Finset.ssubset_iff_subset_ne.mp hi).1))
  have hz : Z.raw g I = 0 := by
    by_cases sub : I ⊆ D
    · have eq : I = D := by
        by_contra ne
        exact hi (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
      exact eq ▸ Z.missing g
    exact R.other g I sub
  change d.coefficient g I = _
  rw [QACorner.Facets.Division.coefficient,dite_eq_right hi,hz]

omit R ret [NumberField k] in
private theorem ext_facets {Y : QACorner.Facets π j J (GK k) U}
    (a : Y.a = Z.a) (base : Y.base = Z.base) (raw : Y.raw = Z.raw) : Y = Z := by
  cases Y
  cases Z
  cases a
  cases base
  cases raw
  rfl

theorem native_division (stable : ∀ g y, inc (ρ' g y) = ρ g (inc y)) :
    d.facets = Z :=
  ext_facets R.slope_eq.symm (R.native_base proj ret d stable) (R.native_raw proj ret d)

end Realizes
end QAInterp.Cut
#print axioms QAInterp.Cut.Realizes.native_coeff
#print axioms QAInterp.Cut.Realizes.native_integral
#print axioms QAInterp.Cut.Realizes.native_base
#print axioms QAInterp.Cut.Realizes.native_raw
#print axioms QAInterp.Cut.Realizes.native_division
