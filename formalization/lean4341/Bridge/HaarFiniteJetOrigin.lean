import Bridge.HaarFiniteJetLift
import Selmer.SwitchBasis

/-!
# Residual independence of the old columns before sampling

Only the chart of the old complex, its degree-one classes, and the
surjective projection to the old group enter the proof. No geometric
data for either future mark are used. The inputs are precisely those
of the old-basis argument in the fixed-realization comparison.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 7100
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open Selmer Frobenius Boundary ContinuousFibre ResidualRows ResidualSplitting
open ActionSwitch ActionSwitch.Sources ActionSwitch.Sources.Origin
open ProjectiveTables Translation
open Module (Basis)

section Plane

variable {k Λ V : Type*} [Field k] [Group Λ] [AddCommGroup V] [Module k V]
  (e : V ≃ₗ[k] k × k) (L : Λ →* Module.End k V)

def planeAction : Λ →* Module.End k (k × k) :=
  (LinearEquiv.conjAlgEquiv k e).toAlgHom.toRingHom.toMonoidHom.comp L

theorem planeAction_apply (g : Λ) (x : V) : planeAction e L g (e x) = e (L g x) := by
  change e (L g (e.symm (e x))) = e (L g x)
  rw [e.symm_apply_apply]

end Plane

variable {k : Type} {R Γ Λ S W V ι Δ S₀ : Type*}
  [Field k] [Group Γ] [Group Λ] [Group Δ]
  [CommRing R] [StarRing R] [AddCommGroup W] [Module R W]
  {f : Translation.Form R W}
  {N : Λ → Filter Λ} {N₀ : Δ → Filter Δ} {A₀ : Sites Δ S₀}
  {O₀ : ∀ v, A₀.D v → Filter (A₀.D v)} {Lold : Δ →* Module.End R W}
  {C : Diagram A₀ Lold N₀ O₀} {χ : Δ →* R}
  {A : Sites Γ S} {c : Frobenius.Cochain f Γ ι} {X : Sources k A N}
  (Y : Origin X c C χ)
  [Algebra k R] [StarRing k] [AddCommGroup V] [Module k V]
  {f₀ : Translation.Form k V} {L₀ : Λ →* Module.End k V} (red : JetReduction c X.π f₀ L₀)
  (e : V ≃ₗ[k] k × k)

def planeReduction : W →+ k × k := e.toLinearMap.toAddMonoidHom.comp red.p

theorem planeReduction_action (g : Λ) (x : W) :
    planeReduction red e (c.L (X.π g) x) = planeAction e L₀ g (planeReduction red e x) := by
  change e (red.p (c.L (X.π g) x)) = planeAction e L₀ g (e (red.p x))
  rw [planeAction_apply, red.act]

theorem planeReduction_kernel (x : W) (hx : planeReduction red e x = 0) :
    x ∈ RingHom.ker red.ρ.toRingHom • (⊤ : Submodule R W) :=
  red.kernel x (e.injective (hx.trans (map_zero e).symm))

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem plane_combination (a : ι → k) (g : Λ) :
    combine a (fun h i => planeReduction red e (c.x (X.π h) i)) g =
      e (Y.liftedColumns red a g) := by
  rw [liftedColumns, Basis.constr_apply_fintype]
  simp only [combine, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  change a i • e (red.p (c.x (X.π g) i)) =
    ((Pi.basisFun k ι).repr a i) • e (red.p (Y.x.global (Y.π g) i))
  rw [Pi.basisFun_repr, Y.global]

variable [Finite R] {Lbase : Δ →* Module.End k V} {C₀ : Diagram A₀ Lbase N₀ O₀}
  (base : Chart.Family red.p (RingHom.ker red.ρ.toRingHom) f χ f₀
    (red.ρ.toMonoidHom.comp χ) C C₀)
  (classes : Classes (RingHom.ker red.ρ.toRingHom) C.differential₀ C.differential₁ Y.x.linear)
  (onto : Function.Surjective Y.π) (compatible : ∀ g, L₀ g = Lbase (Y.π g))
  (nondeg : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0)
  {n : ℕ} (nil : RingHom.ker red.ρ.toRingHom ^ n = ⊥)

include base classes onto compatible nondeg nil in
theorem old_plane_independent (a : ι → k)
    (h : ∃ w, ∀ g, combine a (fun v i => planeReduction red e (c.x (X.π v) i)) g =
      planeAction e L₀ g w - w) : a = 0 := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w, rfl⟩ := e.surjective w
  have surj : Function.Surjective red.ρ.toRingHom :=
    fun b => ⟨algebraMap k R b, red.ρ.commutes b⟩
  let := RingHom.ker_isMaximal_of_surjective red.ρ.toRingHom surj
  have smul : ∀ a x, red.p (a • x) = red.ρ.toRingHom a • red.p x := red.smul_of_pair nondeg
  have ker (x : W) : red.p x = 0 ↔ x ∈ RingHom.ker red.ρ.toRingHom • (⊤ : Submodule R W) := by
    refine ⟨red.kernel x, fun hx => ?_⟩
    refine Submodule.smul_induction_on (p := fun z => red.p z = 0) hx ?_ ?_
    · intro r hr y _
      rw [smul, RingHom.mem_ker.mp hr, zero_smul]
    · intro x y hx hy
      rw [map_add, hx, hy, add_zero]
  have act (g : Δ) (x : W) : red.p (Lold g x) = Lbase g (red.p x) := by
    obtain ⟨g, rfl⟩ := onto g
    rw [← Y.action, red.act, compatible]
  have agree (i : ι) (g : Λ) : Y.liftedColumns red (Pi.single i 1) g =
      red.p ((Y.x.linear (Pi.single i 1)).val.1 (Y.π g)) := by
    rw [Y.x.linear_single, ← Pi.basisFun_apply, liftedColumns, Basis.constr_basis]
    rfl
  apply OldContinuous.independent C C₀ (fun v => (base v).low) Y.x.linear classes smul nil
    (fun v => (base v).terms) ker act red.surj surj rfl (fun v => (base v).compare) a w
  funext g
  obtain ⟨g, rfl⟩ := onto g
  rw [← OldContinuous.columns_inflated C C₀ (fun v => (base v).low) Y.x.linear
    Y.π (Y.liftedColumns red) agree]
  change Lbase (Y.π g) w - w = Y.liftedColumns red a g
  rw [← compatible]
  apply e.injective
  rw [map_sub, ← planeAction_apply, ← plane_combination, hw]

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.planeAction_apply
#print axioms ECPoints.Conductor.HaarFinite.planeReduction_action
#print axioms ECPoints.Conductor.HaarFinite.plane_combination
#print axioms ECPoints.Conductor.HaarFinite.old_plane_independent
