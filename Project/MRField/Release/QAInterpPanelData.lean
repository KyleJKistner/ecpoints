import MRField.Release.QAInterpPushCut
import MRField.Release.QACornerTrace
import MRField.Release.QACornerEdges

/-! The signed character system, action, actual proper point equations
and all edge coordinates of the §6 panel. No top cochain is used. -/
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

omit hp in
theorem switch_signed (i : Fin l) (g : GK k) :
    switch F u v σ i g = η ∅ g / η {i} g := by
  change (η {i} g)⁻¹ / (η ∅ g)⁻¹ = _
  simp only [div_eq_mul_inv,inv_inv,mul_comm]

theorem slope_coordinate (g : GK k) (i : Fin l) :
    QACorner.coordinate (η ∅ g / η {i} g)
      (QACorner.residue p t (slope F u v σ g i)) :=
  QACorner.coordinate_sum _ _ ((exponent_eq _).trans (switch_signed F u v side i g))

theorem grid_weight {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    (ρ : GK k →* Module.End (Coeff.O p t) V) (out : j ∉ J)
    (H : Finset (Fin l)) (hh : H ⊆ D) (g : GK k) (y : V) :
    factor π (slope F u v σ g) H (j::J.toList) • base F u v σ ρ ∅ g y =
      base F u v σ ρ H g y := by
  have nd : (j::J.toList).Nodup := List.nodup_cons.mpr ⟨by simpa using out,J.nodup_toList⟩
  have eq := action F u v σ ∅ H (by simp) _ nd (by simpa using hh) g
  rw [empty_union] at eq
  simp only [base,LinearMap.smul_apply,← mul_smul,eq]

namespace Cut.OnTrace
variable {F u v side}
    {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    {ρ : GK k →* Module.End (Coeff.O p t) V}
    {x : Finset (Fin l) → GK k → V} {c : V}
    {C : Cut F u v side ρ x c j J} {inc : V →ₗ[Coeff.O p t] Trace A p t}
    (T : C.OnTrace inc)
local notation "q" => QACorner.Grid.trace A p t

def onFull := C.push inc (actionOn A p t) (regular_tate p t (Geom A)) T.equivariant

theorem pushed (g : GK k) (S : Finset (Fin l)) :
    eval π (T.onFull.raw g) S = inc (eval π (C.raw g) S) := by
  simp only [onFull,push,eval,map_sum,map_smul]

theorem from_point (S : Finset (Fin l)) (hs : S ⊂ D) :
    (q).FromPoint (Change.model A (η S) (QACorner.Grid.lc F u v side S))
      (fun g => eval π (T.onFull.raw g) S) := by
  intro n
  have hx := T.vertex (fun _ : Unit => Set.univ) (fun _ => η S) S hs (fun _ _ _ => rfl)
  obtain ⟨y,hy⟩ := (hx n).2 ()
  refine ⟨y,fun g => ?_⟩
  refine (congrArg ((q).value n) ((T.pushed g S).trans (congrArg inc (C.read g S hs)))).trans ?_
  have e := hy g (Set.mem_univ _)
  rw [scalar_smul] at e
  exact e

def panel : QACorner.PanelData A T.onFull.facets q where
  char := η
  lc := QACorner.Grid.lc F u v side
  action H hH g n y :=
    (congrArg ((q).value n) (grid_weight F u v side (actionOn A p t) C.out H hH g y)).trans
      (QACorner.Grid.base_at A F u v side H g n y)
  proper := T.from_point

theorem edges : T.panel.Edges := fun g i _ => slope_coordinate F u v side g i

end Cut.OnTrace
end QAInterp
#print axioms QAInterp.switch_signed
#print axioms QAInterp.slope_coordinate
#print axioms QAInterp.grid_weight
#print axioms QAInterp.Cut.OnTrace.pushed
#print axioms QAInterp.Cut.OnTrace.from_point
#print axioms QAInterp.Cut.OnTrace.panel
#print axioms QAInterp.Cut.OnTrace.edges
