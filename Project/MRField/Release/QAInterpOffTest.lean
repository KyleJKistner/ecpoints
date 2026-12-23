import MRField.Release.QAInterpProfile
import MRField.Release.QACornerOffsite

/-! The proper trace equations supply the outside test for any
realized table, including a further inclusion from a chosen lattice. -/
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

theorem off_test {N : Type} [AddCommGroup N] {E : AddMonoid.End N}
    (s : Scale (Primary.operator p (Change.D A p t k)) E b)
    (q : QACorner.Readings (Coeff.pi p t) U E) (sep : q.Separates)
    (selected : ∀ (φ : GK k →* Indices p t) (hc : IsLocallyConstant φ) (i : QACorner.Point),
      localPoint (inc.comp sub) (QACorner.Point.map k i) φ ≤ QACorner.Kummer.working A φ hc s q i)
    (T : C.OnTrace inc) :
    QACorner.OffTest A η Z := by
  intro i good off I hi
  have mem := R.local_mem T (QACorner.Point.map k i) (η I) I hi (fun _ => rfl)
  exact QACorner.Kummer.inertial A (η I) (lc I) (r := i.1) i.2 s q sep good
    (off I hi.1) _ (selected (η I) (lc I) i mem)

end Cut.Realizes

namespace Working.Inclusion
variable {P : QADuality.Piece A p t} {L : Working P} (B : L.Inclusion U)
    {x : Finset (Fin l) → GK k → L.space} {c : L.space}
    {C : Cut F u v side L.rep x c j J} (R : C.Realizes B.inc B.rep h Z)

include R in
theorem off_test (T : (C.push L.space.subtype P.representation P.regular
      (fun _ _ => rfl)).OnTrace P.lattice.subtype) :
    QACorner.OffTest A η Z :=
  (B.ambient R).off_test B.scale B.digits B.separates B.selected_projected T

end Working.Inclusion
end QAInterp
#print axioms QAInterp.Cut.Realizes.off_test
#print axioms QAInterp.Working.Inclusion.off_test
