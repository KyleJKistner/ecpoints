import MRField.Release.QAInterpActiveGrid
import MRField.Release.QADualityCocycles
import MRField.Release.QACornerTower

/-! The coefficient readings required at the top vertex can be obtained
from the existing constituent lattice. There is no cochain choice there. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8400
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField MRField.Orbit MRChecks.Power MRChecks.Action Finset SAV
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
    {p t m l M : ℕ} [hp : Fact p.Prime] (P : QADuality.Piece A p t)
local notation "π" => Coeff.pi p t

def componentReadings : QACorner.Readings π P.lattice P.proj.operator where
  value := P.component
  zero x := Subtype.ext (Subtype.ext x.val.prop.1)
  step n x := by
    apply Subtype.ext
    exact (show QADuality.Trace.digitAt A (π • x.val) n =
      QADuality.param A p t k (QADuality.Trace.digitAt A x.val n) from by
      simpa only [pow_one] using QADuality.Trace.digit_pow A x.val n 1)
  down := P.component_step
  kernel n x h := (P.toLevel_zero n x).mp (Subtype.ext h)
  onto n y h := by
    obtain ⟨x,e⟩ := P.toLevel_surj n ⟨y,h⟩
    exact ⟨x,congrArg Subtype.val e⟩

variable {F : Grid k p m t l M} {u v : Fin l → Fin M} {side : Bool}
    {j : Fin l} {J : Finset (Fin l)} {c : P.lattice}
    {x : Finset (Fin l) → GK k → P.lattice}
    (T : Cut F u v side P.representation x c j J)
local notation "D" => insert j J
local notation "σ" => actSign p t side
local notation "φ" => atVertex F u v side D

theorem upper_weight {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    (ρ : GK k →* Module.End (Coeff.O p t) V) (out : j ∉ J) (g : GK k) (y : V) :
    factor π (slope F u v σ g) D (j::J.toList) • base F u v σ ρ ∅ g y =
    scalar p t (φ g)⁻¹ • ρ g y := by
  have nd : (j::J.toList).Nodup := List.nodup_cons.mpr ⟨by simpa using out,J.nodup_toList⟩
  have eq := action F u v σ ∅ D (by simp) _ nd (by simp) g
  rw [empty_union] at eq
  simp only [base,LinearMap.smul_apply,← mul_smul,eq]
  rfl

theorem compatible_components :
    (componentReadings P).Compatible T.facets (P.action φ (signed_lc _ _ _)) := by
  intro g n y
  change (P.action φ (signed_lc _ _ _)).act g (P.component n y) =
    P.component n (factor π (slope F u v σ g) D (j::J.toList) •
      base F u v σ P.representation ∅ g y)
  rw [upper_weight P.representation T.out]
  exact (P.component_act φ (signed_lc _ _ _) g n y).symm

def componentProjection :
    QACorner.Projection T.facets (P.stable φ (signed_lc _ _ _)) :=
  (componentReadings P).projection _ (compatible_components P T)

theorem componentProjection_red (y : P.lattice) :
    (componentProjection P T).red y = P.toLevel 1 y :=
  (componentReadings P).first _ (compatible_components P T) y

end QAInterp
#print axioms QAInterp.componentReadings
#print axioms QAInterp.upper_weight
#print axioms QAInterp.compatible_components
#print axioms QAInterp.componentProjection
#print axioms QAInterp.componentProjection_red
