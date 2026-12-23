import MRField.Release.QAInterpCutInertia
import MRField.Release.QADualityGrid

/-! The actual normalized constituents on an active grid. An arbitrary
change of primitive cannot force all the shifted values into the second
power of the maximal ideal. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
namespace QAInterp
open MRField MRField.Orbit MRChecks.Power SAV
open scoped Classical
variable {k : Type} [Field k] {A : AbVar k} {p t m l M : ℕ} [hp : Fact p.Prime]
    (C : QADuality.Piece A p t)
    {φ : GK k →* Indices p t} {hc : IsLocallyConstant φ}
local notation "π" => Coeff.pi p t

theorem primitive_adjustment {x : GK k → C.lattice} (ne : ¬ C.KilledAt φ hc x 1)
    (c : C.lattice) :
    ∃ g, π • x g - scalar p t (φ g)⁻¹ • C.representation g c + c ∉
      multiples π 2 C.lattice := by
  by_contra! all
  apply ne
  refine ⟨⟨QADuality.Trace.digitAt A c.val 2,(C.range_iff c.val).mp c.prop 2⟩,fun g => ?_⟩
  have hz := (value_zero _ 2).mpr ((C.multiples_iff _ 2).mpr (all g))
  change π • (x g).val.val 2 - scalar p t (φ g)⁻¹ •
    untwisted (pointAction A k) p t g (c.val.val 2) + c.val.val 2 = 0 at hz
  rw [(x g).val.prop.2 1,scalar_smul] at hz
  change (x g).val.val 1 =
    shift (LastStep p t) (Geom A) (φ g)⁻¹
      (untwisted (pointAction A k) p t g (c.val.val 2)) - c.val.val 2
  exact sub_eq_zero.mp (by rw [sub_sub_eq_add_sub,add_sub_right_comm]; exact hz)

variable [NumberField k] {F : Grid k p m t l M} {u v : Fin l → Fin M} {side : Bool}
    {j : Fin l} {J : Finset (Fin l)} {c : C.lattice}
    (active : ∀ S ⊂ insert j J, C.Active m side (F.χ (vertex u v S)))
local notation "X" => C.values side F u v
include active

theorem active_on_trace (T : Cut F u v side C.representation X c j J) :
    T.OnTrace C.lattice.subtype := by
  refine ⟨Subtype.val_injective,fun _ _ => rfl,fun y q => (C.multiples_iff y q).mp,?_⟩
  intro S hs
  obtain ⟨o,hx,_,_⟩ := C.valid side _ (active S hs)
  exact hx.local_mem (fun _ : Unit => Set.univ) (fun _ => atVertex F u v side S)
    (fun _ _ _ => rfl)

theorem active_primitive (c : C.lattice) (S : Finset (Fin l)) (hs : S ⊂ insert j J) :
    ∃ g, shifted F u v (actSign p t side) C.representation X c S g ∉
      multiples π 2 C.lattice := by
  obtain ⟨_,_,ne,_⟩ := C.valid side _ (active S hs)
  exact primitive_adjustment C ne c

end QAInterp
#print axioms QAInterp.primitive_adjustment
#print axioms QAInterp.active_on_trace
#print axioms QAInterp.active_primitive
