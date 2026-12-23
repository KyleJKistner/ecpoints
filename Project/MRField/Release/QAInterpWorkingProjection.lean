import MRField.Release.QAInterpWorkingTable
import MRField.Release.QACornerIntegral

/-! The proper table itself supplies the upper action and readings.
The upper character is sufficient, even on a punctured panel. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 8600
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField Orbit MRChecks.Power MRChecks.Action Finset SAV
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
    {p t m l M : ℕ} [hp : Fact p.Prime] {P : QADuality.Piece A p t} (L : Working P)
local notation "π" => Coeff.pi p t

namespace Working

theorem separates : L.digits.Separates := by
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext n
  have eq : P.component n x.val = P.component n y.val :=
    (L.return_value n x).symm.trans ((congrArg L.index.restore (he n)).trans (L.return_value n y))
  exact congrArg (fun z : P.proj.e.range => z.val.val) eq

theorem motion (φ : GK k →* Indices p t) (hc : IsLocallyConstant φ) (g : GK k) (x : L.space) :
    L.digits.motion (L.commutes φ hc) L.complete L.separates g x =
      scalar p t (φ g)⁻¹ • L.rep g x := by
  apply L.separates
  intro n
  exact (L.digits.move _ _ _ g x n).trans (L.at_twist φ hc g n x).symm

variable {F : Grid k p m t l M} {u v : Fin l → Fin M} {side : Bool}
    {j : Fin l} {J : Finset (Fin l)} {c : L.space}
    {x : Finset (Fin l) → GK k → L.space}
    (T : Cut F u v side L.rep x c j J)
local notation "D" => insert j J
local notation "σ" => actSign p t side
local notation "ψ" => atVertex F u v side D
local notation "lc" => signed_lc _ _ _

theorem compatible : L.digits.Compatible T.facets (L.action ψ lc) := by
  intro g n y
  refine (L.at_twist ψ lc g n y).symm.trans ?_
  exact congrArg (L.digits.value n) (upper_weight (F := F) (u := u) (v := v)
    (side := side) L.rep T.out g y).symm

def projection : QACorner.Projection T.facets (L.commutes ψ lc) :=
  L.digits.projection _ (L.compatible T)

theorem red (x : L.space) : (L.projection T).red x = L.digits.cut 1 x :=
  L.digits.first _ (L.compatible T) x

theorem returned (x : L.space) :
    L.index.restore ((L.projection T).red x).val = P.component 1 x.val := by
  rw [L.red]
  exact L.return_value 1 x

end Working
end QAInterp
#print axioms QAInterp.Working.separates
#print axioms QAInterp.Working.motion
#print axioms QAInterp.Working.compatible
#print axioms QAInterp.Working.projection
#print axioms QAInterp.Working.red
#print axioms QAInterp.Working.returned
