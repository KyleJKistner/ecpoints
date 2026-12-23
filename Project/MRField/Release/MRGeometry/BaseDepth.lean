import MRField.Conductor
import OAI.NumberTheory.Transcendence.Arith.CFT.HeckeNorm

/-! # The conductor at every finite place is unchanged by a field isomorphism -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
namespace MRGeometry.Base
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT MRField NumberField
open scoped Classical
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    (e : k ≃+* K) {v : FinPlace k} {w : FinPlace K}

theorem reverse_place (hw : w.comap e.toRingHom = v) :
    v.comap e.symm.toRingHom = w :=
  Place.fin.inj (Place.comap_symm_eq e (FinPlace.over hw))

theorem step (hw : w.comap e.toRingHom = v) : w.step = v.step := by
  simpa only [FinPlace.relE_equiv, pow_one] using FinPlace.step_pow_relE hw

theorem norm_place (hw : w.comap e.toRingHom = v) :
    w.asIdeal.absNorm = v.asIdeal.absNorm := by
  simpa only [FinPlace.relF_equiv, pow_one] using FinPlace.absNorm_relF hw

theorem near_one {v : Place k} {w : Place K} (hw : w.comap e.toRingHom = v)
    (x : w.Completionˣ) :
    ‖(Place.normMap hw x).val - 1‖ = ‖x.val - 1‖ := by
  rw [Place.normMap_equiv e hw]
  let h := Place.comap_symm_eq e hw
  change ‖Place.map e.symm.toRingHom h x.val - 1‖ = ‖x.val - 1‖
  simpa only [dist_eq_norm,map_one] using
    (Place.map_isometry e.symm.toRingHom h).dist_eq x.val 1

theorem close_iff (hw : w.comap e.toRingHom = v) (x : w.place.Completionˣ) (n : ℕ) :
    Cond.close v (Place.normMap (FinPlace.over hw) x) n ↔ Cond.close w x n := by
  cases n with
  | zero => rfl
  | succ d =>
    rw [Cond.close,Cond.close,near_one e (FinPlace.over hw),step e hw]

variable (ψ : Hecke k)

theorem depth_le (hw : w.comap e.toRingHom = v) :
    Cond.depth (ψ.baseChange e.toRingHom) w ≤ Cond.depth ψ v := by
  apply (Cond.spec _ _).mpr
  intro x hx h
  rw [Hecke.component_baseChange ψ (FinPlace.over hw)]
  exact (Cond.spec ψ v).mp le_rfl _ ((Place.normMap_mem _ x).mpr hx)
    ((close_iff e hw x _).mpr h)

theorem depth_eq (hw : w.comap e.toRingHom = v) :
    Cond.depth (ψ.baseChange e.toRingHom) w = Cond.depth ψ v := by
  refine le_antisymm (depth_le e ψ hw) ?_
  have g := depth_le e.symm (ψ.baseChange e.toRingHom) (reverse_place e hw)
  rw [← Hecke.baseChange_comp,show e.symm.toRingHom.comp e.toRingHom = RingHom.id k by
    ext x; exact e.symm_apply_apply x,Hecke.baseChange_id] at g
  exact g

theorem ram_iff (hw : w.comap e.toRingHom = v) :
    w ∈ Cond.ram (ψ.baseChange e.toRingHom) ↔ v ∈ Cond.ram ψ := by
  rw [← Cond.positive,← Cond.positive,depth_eq e ψ hw]

theorem same_size : Cond.size (ψ.baseChange e.toRingHom) = Cond.size ψ := by
  rw [Cond.formula,Cond.formula]
  refine Finset.prod_bij' (fun w _ => w.comap e.toRingHom)
    (fun v _ => v.comap e.symm.toRingHom) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    exact (ram_iff e ψ rfl).mp hw
  · intro v hv
    exact (ram_iff e ψ (reverse_place e.symm (w := v) rfl)).mpr hv
  · exact fun w _ => reverse_place e (w := w) rfl
  · exact fun v _ => reverse_place e.symm (w := v) rfl
  · intro w _
    rw [depth_eq e ψ (w := w) rfl,norm_place e (w := w) rfl]

end MRGeometry.Base
#print axioms MRGeometry.Base.depth_eq
#print axioms MRGeometry.Base.ram_iff
#print axioms MRGeometry.Base.same_size
