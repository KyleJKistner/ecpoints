import MRField.Release.QAInterpInclusion

/-! The projection, action and intrinsic local rules for a further
lattice realizing the proper coefficients, on either sign. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 8700
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField Orbit MRScout.Lattice SAV MRChecks.Power MRChecks.Action Finset
open scoped Classical
namespace Working.Inclusion
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
    {p t m l M h : ℕ} [hp : Fact p.Prime] {P : QADuality.Piece A p t} {L : Working P}
    {U : Type} [AddCommGroup U] [Module (Coeff.O p t) U] (B : L.Inclusion U)
    {F : Grid k p m t l M} {u v : Fin l → Fin M} {side : Bool}
    {j : Fin l} {J : Finset (Fin l)} {c : L.space}
    {x : Finset (Fin l) → GK k → L.space}
    {T : Cut F u v side L.rep x c j J}
    {Z : QACorner.Facets (Coeff.pi p t) j J (GK k) U}
    (R : T.Realizes B.inc B.rep h Z)
local notation "π" => Coeff.pi p t
local notation "D" => insert j J
local notation "ψ" => atVertex F u v side D
local notation "lc" => signed_lc _ _ _
include R

theorem compatible : B.digits.Compatible Z (B.action ψ lc) :=
  fun g n y => (B.at_twist ψ lc g n y).symm.trans
    (congrArg (B.digits.value n) (R.weight g y).symm)

def projection : QACorner.Projection Z (B.commutes ψ lc) :=
  B.digits.projection _ (B.compatible R)

theorem red (y : U) : (B.projection R).red y = B.digits.cut 1 y :=
  B.digits.first _ (B.compatible R) y

theorem first (y : U) :
    B.index.restore ((B.projection R).red y).val = L.digits.value 1 (B.inc y) :=
  (congrArg B.index.restore (congrArg Subtype.val (B.red R y))).trans (B.restore 1 y)

theorem continuous (cont : T.facets.continuous) : Z.continuous :=
  R.continuous B.inj B.in_range cont

theorem ambient :
    (T.push L.space.subtype P.representation P.regular (fun _ _ => rfl)).Realizes
      (L.space.subtype.comp B.inc) B.rep h Z :=
  T.push_realizes _ _ _ _ R

theorem local_mem (onT : (T.push L.space.subtype P.representation P.regular
      (fun _ _ => rfl)).OnTrace P.lattice.subtype)
    (φ : GK k →* Indices p t) (hc : IsLocallyConstant φ) (i : QACorner.Point)
    (S : Finset (Fin l)) (hs : S ⊂ D)
    (same : ∀ g, atVertex F u v side S (QACorner.Point.map k i g) = φ (QACorner.Point.map k i g)) :
    MRChecks.Interpolation.eval π (Z.atSite (QACorner.Point.map k i)) S ∈
      B.digits.condition (B.localRule φ hc i) :=
  B.selected φ hc i ((B.ambient R).local_mem onT _ φ S hs same)

end Working.Inclusion
end QAInterp
#print axioms QAInterp.Working.Inclusion.compatible
#print axioms QAInterp.Working.Inclusion.projection
#print axioms QAInterp.Working.Inclusion.red
#print axioms QAInterp.Working.Inclusion.first
#print axioms QAInterp.Working.Inclusion.continuous
#print axioms QAInterp.Working.Inclusion.ambient
#print axioms QAInterp.Working.Inclusion.local_mem
