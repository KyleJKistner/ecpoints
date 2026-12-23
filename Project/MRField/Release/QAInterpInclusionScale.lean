import MRField.Release.QAInterpInclusion
import MRField.Release.QACornerScaled

/-! Compose all lattice maps to use the original Kummer local rule.
Separately the change from the chosen lattice has only the final loss. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8800
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField Orbit MRScout.Lattice SAV MRChecks.Power
open scoped Classical
namespace Working
variable {k : Type} [Field k] [NumberField k] {A : AbVar k} {p t : ℕ}
    [hp : Fact p.Prime] {P : QADuality.Piece A p t} (L : Working P)
    (φ : GK k →* Indices p t) (hc : IsLocallyConstant φ)
local notation "π" => Coeff.pi p t
local notation "α" => Primary.action p (Change.model A φ hc)
local notation "op" => Primary.operator p (Change.D A p t k)

theorem exhausts : MRScout.Lattice.Graph.Exhausts L.index.operator :=
  (Primary.exhausts (ramified p t (pointAction A k) 1 (IsLocallyConstant.const _))).descend L.scale

theorem local_projected (i : QACorner.Point) :
    L.localRule φ hc i = QACorner.Kummer.projected A φ hc L.scale i := rfl

namespace Inclusion
variable {L} {U : Type} [AddCommGroup U] [Module (Coeff.O p t) U] (B : L.Inclusion U)

abbrev scale : Scale op B.index.operator (P.l+L.loss+B.loss) :=
  L.scale.comp B.index.scale

theorem full_carries : Carries B.scale α (B.action φ hc) :=
  (L.scale_action φ hc).comp (B.carries φ hc)

theorem exhausts : MRScout.Lattice.Graph.Exhausts B.index.operator := L.exhausts.descend B.index.scale

theorem return_preserves (i : QACorner.Point) :
    (L.localRule φ hc i).Preserves (B.index.scale.back.comp B.index.scale.out) :=
  LatticeDigits.preserves L.digits B.inc (L.localRule φ hc i) B.loss

private theorem rule_ext {G M : Type} [AddCommGroup M] {D : AddMonoid.End M}
    {d d' : QACorner.LocalRule D G} (h : d.test = d'.test) : d = d' := by
  cases d
  cases d'
  cases h
  rfl

theorem local_projected (i : QACorner.Point) :
    B.localRule φ hc i = QACorner.Kummer.projected A φ hc B.scale i := by
  apply rule_ext
  exact (QACorner.Kummer.original A φ hc i).push_comp L.scale.out L.scale.forward
    B.index.proj B.index.map_parameter

theorem selected_projected (i : QACorner.Point) :
    localPoint (L.embed.comp B.inc) (QACorner.Point.map k i) φ ≤
      QACorner.Kummer.working A φ hc B.scale B.digits i := by
  have h := B.selected φ hc i
  rw [B.local_projected φ hc i] at h
  exact h

end Inclusion
end Working
end QAInterp
#print axioms QAInterp.Working.exhausts
#print axioms QAInterp.Working.local_projected
#print axioms QAInterp.Working.Inclusion.full_carries
#print axioms QAInterp.Working.Inclusion.exhausts
#print axioms QAInterp.Working.Inclusion.return_preserves
#print axioms QAInterp.Working.Inclusion.local_projected
#print axioms QAInterp.Working.Inclusion.selected_projected
