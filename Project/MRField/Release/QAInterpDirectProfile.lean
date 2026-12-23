import MRField.Release.QAInterpHybridSites

/-! A proper table originally valued in the saturated piece can be
realized directly in a stable sublattice. This includes scaled
point tables by their OnTrace proof. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 8900
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField Orbit MRScout.Lattice SAV MRChecks.Power Finset
open scoped Classical
namespace Working
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
    {p t m l M h : ℕ} [hp : Fact p.Prime] {P : QADuality.Piece A p t} (L : Working P)
    {F : Grid k p m t l M} {u v : Fin l → Fin M} {side : Bool}
    {j : Fin l} {J : Finset (Fin l)} {c : P.lattice}
    {x : Finset (Fin l) → GK k → P.lattice}
    {C : Cut F u v side P.representation x c j J}
    {Z : QACorner.Facets (Coeff.pi p t) j J (GK k) (↥L.space)}
    (R : C.Realizes L.space.subtype L.rep h Z)
local notation "π" => Coeff.pi p t
local notation "D" => insert j J
local notation "η" => atVertex F u v side
local notation "lc" => QACorner.Grid.lc F u v side

omit [NumberField k] in
theorem in_range (x : P.lattice) : π^L.loss • x ∈ LinearMap.range L.space.subtype :=
  ⟨⟨_,L.inside ⟨x,rfl⟩⟩,rfl⟩

theorem selected_projected (φ : GK k →* Indices p t) (hc : IsLocallyConstant φ)
    (i : QACorner.Point) :
    localPoint L.embed (QACorner.Point.map k i) φ ≤
      QACorner.Kummer.working A φ hc L.scale L.digits i :=
  L.selected φ hc i

include R

theorem realized : L.digits.Compatible Z (L.action (η D) (lc D)) :=
  working_compatible P L.space L.stable L.inside R

def direct : QACorner.Projection Z (L.commutes (η D) (lc D)) :=
  L.digits.projection _ (L.realized R)

theorem direct_red (x : L.space) : (L.direct R).red x = L.digits.cut 1 x :=
  L.digits.first _ (L.realized R) x

theorem direct_profile (cont : C.facets.continuous) (H : C.OnTrace P.lattice.subtype) :
    QACorner.Profile A η (lc D) (lc ∅) Z L.scale L.digits :=
  R.profile L.scale L.digits (R.continuous Subtype.val_injective L.in_range cont)
    L.selected_projected H

theorem direct_off (H : C.OnTrace P.lattice.subtype) : QACorner.OffTest A η Z :=
  R.off_test L.scale L.digits L.separates L.selected_projected H

end Working
end QAInterp
#print axioms QAInterp.Working.in_range
#print axioms QAInterp.Working.selected_projected
#print axioms QAInterp.Working.realized
#print axioms QAInterp.Working.direct
#print axioms QAInterp.Working.direct_red
#print axioms QAInterp.Working.direct_profile
#print axioms QAInterp.Working.direct_off
