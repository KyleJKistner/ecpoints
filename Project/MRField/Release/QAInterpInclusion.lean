import MRField.Release.QAInterpWorkingProjection
import MRField.Release.QAInterpBelow

/-! A further change of lattice within the chosen stable lattice.
The cost is measured relative to this lattice on either sign. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8700
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField Orbit MRScout.Lattice SAV MRChecks.Power
open scoped Classical
namespace Working
variable {k : Type} [Field k] [NumberField k] {A : AbVar k} {p t : ℕ}
    [hp : Fact p.Prime] {P : QADuality.Piece A p t} (L : Working P)
local notation "π" => Coeff.pi p t

structure Inclusion (U : Type) [AddCommGroup U] [Module (Coeff.O p t) U] where
  inc : U →ₗ[Coeff.O p t] ↥L.space
  inj : Function.Injective inc
  rep : SAV.GK k →* Module.End (Coeff.O p t) U
  equiv : ∀ g y, inc (rep g y) = L.rep g (inc y)
  loss : ℕ
  inside : multiples (Coeff.pi p t) loss ↥L.space ≤ LinearMap.range inc

def restrict (S : Submodule (Coeff.O p t) ↥L.space)
    (stable : ∀ g, ∀ z ∈ S, L.rep g z ∈ S)
    (b : ℕ) (inside : multiples (Coeff.pi p t) b ↥L.space ≤ S) :
    L.Inclusion ↥S where
  inc := S.subtype
  inj := Subtype.val_injective
  rep := subAction L.rep S stable
  equiv _ _ := rfl
  loss := b
  inside := fun x hx => ⟨⟨x,inside hx⟩,rfl⟩

namespace Inclusion
variable {L} {U : Type} [AddCommGroup U] [Module (Coeff.O p t) U]
  (J : L.Inclusion U) (φ : GK k →* Indices p t) (hc : IsLocallyConstant φ)

abbrev index := LatticeDigits.index L.digits (LinearMap.range J.inc) J.loss

abbrev digits := LatticeDigits.below L.digits J.inc J.inj J.inside

omit [NumberField k] in
theorem in_range (x : L.space) : π^J.loss • x ∈ LinearMap.range J.inc :=
  J.inside ⟨x,rfl⟩

theorem complete : J.digits.Complete :=
  LatticeDigits.below_complete _ _ _ _ L.complete

theorem separates : J.digits.Separates :=
  LatticeDigits.below_separates _ _ _ _ L.separates

theorem restore (n : ℕ) (x : U) :
    J.index.restore (J.digits.value n x) = L.digits.value n (J.inc x) :=
  LatticeDigits.below_restore _ _ _ _ n x

omit [NumberField k] in
theorem twist_eq (g : GK k) (x : U) :
    J.inc (scalar p t (φ g)⁻¹ • J.rep g x) =
      scalar p t (φ g)⁻¹ • L.rep g (J.inc x) :=
  (map_smul J.inc _ _).trans (congrArg (scalar p t (φ g)⁻¹ • ·) (J.equiv g x))

theorem invariant : J.index.Invariant (L.action φ hc) := by
  rintro g _ ⟨x,hx,rfl⟩
  have mem : scalar p t (φ g)⁻¹ • L.rep g x ∈ LinearMap.range J.inc := by
    obtain ⟨y,hy⟩ := hx
    exact ⟨_,(J.twist_eq φ g y).trans
      (congrArg (fun v => scalar p t (φ g)⁻¹ • L.rep g v) hy)⟩
  exact ⟨_,mem,L.at_twist φ hc g J.loss x⟩

abbrev action := J.index.action (L.action φ hc) (J.invariant φ hc)

theorem carries : Carries J.index.scale (L.action φ hc) (J.action φ hc) :=
  J.index.carries (L.action φ hc) _ (L.commutes φ hc)

theorem commutes : (J.action φ hc).stable J.index.operator :=
  (J.carries φ hc).stable (L.commutes φ hc)

theorem at_twist (g : GK k) (n : ℕ) (x : U) :
    J.digits.value n (scalar p t (φ g)⁻¹ • J.rep g x) =
      (J.action φ hc).act g (J.digits.value n x) := by
  have e := (congrArg (L.digits.value (n+J.loss)) (J.twist_eq φ g x)).trans
    (L.at_twist φ hc g (n+J.loss) (J.inc x))
  exact (congrArg J.index.proj e).trans ((J.carries φ hc).out _ _)

theorem motion (g : GK k) (x : U) :
    J.digits.motion (J.commutes φ hc) J.complete J.separates g x =
      scalar p t (φ g)⁻¹ • J.rep g x :=
  J.separates _ _ (fun n => (J.digits.move _ _ _ g x n).trans (J.at_twist φ hc g n x).symm)

abbrev localRule (i : QACorner.Point) :=
  (L.localRule φ hc i).push J.index.proj J.index.map_parameter

theorem condition (i : QACorner.Point) (x : QACorner.Point.group k i → U) :
    x ∈ J.digits.condition (J.localRule φ hc i) ↔
      J.inc ∘ x ∈ L.digits.condition (L.localRule φ hc i) :=
  LatticeDigits.below_condition _ _ _ _ _

theorem selected (i : QACorner.Point) :
    localPoint (L.embed.comp J.inc) (QACorner.Point.map k i) φ ≤
      J.digits.condition (J.localRule φ hc i) :=
  fun x hx => (J.condition φ hc i x).mpr (L.selected φ hc i hx)

end Inclusion
end Working
end QAInterp
#print axioms QAInterp.Working.restrict
#print axioms QAInterp.Working.Inclusion.in_range
#print axioms QAInterp.Working.Inclusion.twist_eq
#print axioms QAInterp.Working.Inclusion.complete
#print axioms QAInterp.Working.Inclusion.separates
#print axioms QAInterp.Working.Inclusion.restore
#print axioms QAInterp.Working.Inclusion.invariant
#print axioms QAInterp.Working.Inclusion.carries
#print axioms QAInterp.Working.Inclusion.at_twist
#print axioms QAInterp.Working.Inclusion.motion
#print axioms QAInterp.Working.Inclusion.condition
#print axioms QAInterp.Working.Inclusion.selected
