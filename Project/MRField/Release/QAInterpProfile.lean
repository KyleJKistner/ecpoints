import MRField.Release.QAInterpPanelData
import MRField.Release.QAInterpInclusionProjection
import MRField.Release.QAInterpInclusionScale
import MRField.Release.QACornerProfile

/-! The §6 profile of an actual realized proper table, including
both local membership tests and the off-axis residual slopes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9100
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField Orbit MRScout.Lattice SAV MRChecks.Power MRChecks.Interpolation Finset
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
    {p t m l M h b : ℕ} [hp : Fact p.Prime]
    {U : Type} [AddCommGroup U] [Module (Coeff.O p t) U]
    {F : Grid k p m t l M} {u v : Fin l → Fin M} {side : Bool}
    {j : Fin l} {J : Finset (Fin l)}
    {Z : QACorner.Facets (Coeff.pi p t) j J (GK k) U}
local notation "π" => Coeff.pi p t
local notation "D" => insert j J
local notation "η" => atVertex F u v side
local notation "lc" => QACorner.Grid.lc F u v side
local notation "s₀" => QACorner.residue p t

namespace Cut.Realizes
variable {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    {ρ : GK k →* Module.End (Coeff.O p t) V}
    {x : Finset (Fin l) → GK k → V} {c : V}
    {C : Cut F u v side ρ x c j J} {inc : V →ₗ[Coeff.O p t] Trace A p t}
    {sub : U →ₗ[Coeff.O p t] V} {ρ' : GK k →* Module.End (Coeff.O p t) U}
    (R : C.Realizes sub ρ' h Z) (T : C.OnTrace inc)
include R

theorem pushed_digit (g : GK k) (i : Fin l) :
    Z.digit s₀ g i = T.onFull.facets.digit s₀ g i := by
  rw [QACorner.Facets.digit,R.slope_eq]
  rfl

theorem profile {N : Type} [AddCommGroup N] {E : AddMonoid.End N}
    (s : Scale (Primary.operator p (Change.D A p t k)) E b)
    (q : QACorner.Readings (Coeff.pi p t) U E) (cont : Z.continuous)
    (selected : ∀ (φ : GK k →* Indices p t) (hc : IsLocallyConstant φ) (i : QACorner.Point),
      localPoint (inc.comp sub) (QACorner.Point.map k i) φ ≤ QACorner.Kummer.working A φ hc s q i)
    (T : C.OnTrace inc) :
    QACorner.Profile A η (lc D) (lc ∅) Z s q := by
  refine ⟨cont,?_,?_,?_⟩
  · intro g i hi
    rw [R.pushed_digit T]
    exact T.edges g i hi
  · intro i many same
    obtain ⟨still,hz⟩ := T.panel.stationary (QACorner.Point.map k i) T.edges many same
    refine ⟨⟨q.saturated _,fun H hh => selected _ _ _
      (R.local_mem T _ _ H hh (same H hh))⟩,?_,?_⟩
    · exact fun g a ha => (R.pushed_digit T _ _).trans (still g a ha)
    exact fun g => (R.pushed_digit T _ _).trans (hz g)
  intro i a ha same
  refine ⟨⟨q.saturated _,q.saturated _,?_⟩,?_⟩
  · intro H hh
    by_cases mem : a ∈ H
    · rw [ite_eq_left mem]
      exact selected _ _ _ (R.local_mem T _ _ H hh (same.hi H hh mem))
    rw [ite_eq_right mem]
    exact selected _ _ _ (R.local_mem T _ _ H hh (same.lo H hh mem))
  have hz := T.panel.change_at (QACorner.Point.map k i) T.edges a ha (θ := η ∅) same.lo
  exact fun g i hi ne => (R.pushed_digit T _ _).trans (hz g i hi ne)

end Cut.Realizes

namespace Working.Inclusion
variable {P : QADuality.Piece A p t} {L : Working P} (B : L.Inclusion U)
    {x : Finset (Fin l) → GK k → L.space} {c : L.space}
    {C : Cut F u v side L.rep x c j J} (R : C.Realizes B.inc B.rep h Z)

include R in
theorem profile (T : (C.push L.space.subtype P.representation P.regular
      (fun _ _ => rfl)).OnTrace P.lattice.subtype) (cont : C.facets.continuous) :
    QACorner.Profile A η (lc D) (lc ∅) Z B.scale B.digits :=
  (B.ambient R).profile B.scale B.digits (B.continuous R cont) B.selected_projected T

end Working.Inclusion
end QAInterp
#print axioms QAInterp.Cut.Realizes.pushed_digit
#print axioms QAInterp.Cut.Realizes.profile
#print axioms QAInterp.Working.Inclusion.profile
