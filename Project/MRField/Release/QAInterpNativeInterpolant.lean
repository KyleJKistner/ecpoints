import MRField.Release.QAInterpPanelData
import MRField.Release.QACornerInterpolant

/-! The actual unsifted proper point cochains supply the §6 Interpolant.
The raw polynomial, shift and vertices are retained definitionally. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 8600
namespace QAInterp
open MRField Orbit SAV MRChecks.Power MRChecks.Interpolation MRChecks.Action Finset
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k} {p m t l M : ℕ}
  [hp : Fact p.Prime] (F : Grid k p m t l M) (u v : Fin l → Fin M) (side : Bool)
  {j : Fin l} {J : Finset (Fin l)}
local notation "π" => Coeff.pi p t
local notation "σ" => actSign p t side
local notation "D" => insert j J
local notation "η" => atVertex F u v side

namespace Cut.OnTrace
variable {F u v side}
    {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    {ρ : GK k →* Module.End (Coeff.O p t) V}
    {x : Finset (Fin l) → GK k → V} {c : V}
    {C : Cut F u v side ρ x c j J} {inc : V →ₗ[Coeff.O p t] Trace A p t}
    (T : C.OnTrace inc)
local notation "q" => QACorner.Grid.trace A p t

include T in
theorem points_at :
    QACorner.Grid.PointsAt A F u v side j J (fun S g => inc (x S g)) := by
  intro S hs n
  obtain ⟨y,hy⟩ := (T.global S hs n).2 ()
  refine ⟨y,fun g => ?_⟩
  have e := hy g (Set.mem_univ _)
  rw [scalar_smul] at e
  exact e

def interpolant : QACorner.Grid.Interpolant A F u v side j J where
  out := C.out
  x S g := inc (x S g)
  shift := inc c
  points := T.points_at
  raw := T.onFull.raw
  valid := ⟨T.onFull.missing,T.onFull.read,T.onFull.facets.proper⟩

theorem native_facets : T.interpolant.facets = T.onFull.facets := rfl

theorem native_panel : T.interpolant.panel = T.panel := rfl

end Cut.OnTrace
end QAInterp
#print axioms QAInterp.Cut.OnTrace.points_at
#print axioms QAInterp.Cut.OnTrace.interpolant
#print axioms QAInterp.Cut.OnTrace.native_facets
#print axioms QAInterp.Cut.OnTrace.native_panel
