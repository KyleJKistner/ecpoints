import MRField.Release.QAInterpCompression
import MRField.Release.QAInterpDirectProfile
import MRField.Release.QAInterpInclusionScale
import MRField.Release.QAInterpPanelData
import MRField.Release.QACornerPanel

/-! Compute the native §6 Tate projection on every full trace element.
On the chosen piece it is scaled compression. A further lattice change
composes this compression with the new one. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField Orbit MRScout.Lattice SAV MRChecks.Power Finset
open scoped Classical
namespace Working
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
    {p t : ℕ} [hp : Fact p.Prime] {P : QADuality.Piece A p t} (L : Working P)
    (φ : GK k →* Indices p t) (hc : IsLocallyConstant φ)
local notation "π" => Coeff.pi p t
local notation "q" => QACorner.Grid.trace A p t
local notation "ram" => ramified p t (pointAction A k) φ hc
local notation "compress₁" => Scaled.compress L.space.subtype Subtype.val_injective L.in_range

theorem compression_digit (x : P.lattice) (n : ℕ) :
    L.digits.value n (compress₁ x) = L.index.proj (P.component n x) := by
  have eq : L.space.subtype (compress₁ x) = π^L.loss • x :=
    Scaled.compress_val _ _ _ x
  exact congrArg L.index.proj
    ((congrArg ((componentReadings P).value (n+L.loss)) eq).trans
      (((componentReadings P).scale (n+L.loss) L.loss x).trans (P.component_pow n L.loss x)))

theorem native_projection (y : Trace A p t) :
    (q).project L.digits ram L.scale L.complete L.separates y = compress₁ (P.project y) := by
  apply L.separates
  intro n
  exact ((q).project_at L.digits ram L.scale L.complete L.separates y n).trans
    (L.compression_digit (P.project y) n).symm

theorem native_on_piece (x : P.lattice) :
    (q).project L.digits ram L.scale L.complete L.separates x.val =
      π^P.l • compress₁ x := by
  rw [L.native_projection φ hc,P.project_on,map_smul]

theorem native_on_space (x : L.space) :
    (q).project L.digits ram L.scale L.complete L.separates (L.embed x) =
      π^(P.l+L.loss) • x := by
  exact (L.native_on_piece φ hc x.val).trans
    ((congrArg (π^P.l • ·) (Scaled.compress_inc L.space.subtype Subtype.val_injective L.in_range x)).trans
      (by rw [pow_add π,mul_smul]))

namespace Inclusion
variable {L} {U : Type} [AddCommGroup U] [Module (Coeff.O p t) U] (B : L.Inclusion U)
local notation "compress₂" => Scaled.compress B.inc B.inj B.in_range

theorem compression_digit (x : L.space) (n : ℕ) :
    B.digits.value n (compress₂ x) = B.index.proj (L.digits.value n x) := by
  have eq : B.inc (compress₂ x) = π^B.loss • x := Scaled.compress_val _ _ _ x
  exact congrArg B.index.proj
    ((congrArg (L.digits.value (n+B.loss)) eq).trans
      ((L.digits.scale (n+B.loss) B.loss x).trans (L.digits.lower n B.loss x)))

theorem native_projection (y : Trace A p t) :
    (q).project B.digits ram B.scale B.complete B.separates y =
      compress₂ ((q).project L.digits ram L.scale L.complete L.separates y) := by
  apply B.separates
  intro n
  exact ((q).project_at B.digits ram B.scale B.complete B.separates y n).trans
    ((congrArg B.index.proj ((q).project_at L.digits ram L.scale L.complete L.separates y n).symm).trans
      (B.compression_digit _ n).symm)

theorem native_on_space (x : L.space) :
    (q).project B.digits ram B.scale B.complete B.separates (L.embed x) =
      π^(P.l+L.loss) • compress₂ x := by
  rw [B.native_projection φ hc,L.native_on_space φ hc,map_smul]

theorem native_on_image (x : U) :
    (q).project B.digits ram B.scale B.complete B.separates (L.embed (B.inc x)) =
      π^(P.l+L.loss+B.loss) • x := by
  rw [B.native_on_space φ hc,Scaled.compress_inc,pow_add π (P.l+L.loss),mul_smul]

end Inclusion
end Working
end QAInterp
#print axioms QAInterp.Working.compression_digit
#print axioms QAInterp.Working.native_projection
#print axioms QAInterp.Working.native_on_piece
#print axioms QAInterp.Working.native_on_space
#print axioms QAInterp.Working.Inclusion.compression_digit
#print axioms QAInterp.Working.Inclusion.native_projection
#print axioms QAInterp.Working.Inclusion.native_on_space
#print axioms QAInterp.Working.Inclusion.native_on_image
