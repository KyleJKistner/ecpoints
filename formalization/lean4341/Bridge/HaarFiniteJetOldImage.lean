import Bridge.HaarFiniteJetOrigin
import Bridge.HaarFiniteJetTest
import Bridge.HaarFiniteJetCurve

/-!
# The old joint kernel for the actual elliptic residual representation

Both image branches follow from `Curve.residual_joint_values`. The old
chart and degree-one classes give independence before any new prime is
chosen. The scalar actions, prime-to-mark support and identification of
the residual representation are separate arithmetic data.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 7400
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open Selmer Boundary ContinuousFibre ResidualRows ResidualSplitting Translation
open ActionSwitch ActionSwitch.Sources ActionSwitch.Sources.Origin ProjectiveTables
open ECPoints.Curve SAV OAI.NumberTheory.RankCircuits.XL North Reef Gal
open scoped Classical

section Pair

variable {k R W V Γ Λ ι : Type*}
  [Field k] [CommRing R] [StarRing R] [StarRing k] [Algebra k R]
  [Group Γ] [Group Λ] [AddCommGroup W] [Module R W] [AddCommGroup V] [Module k V]
  {f : Form R W} {f₀ : Form k V} {c : Frobenius.Cochain f Γ ι}
  {L₀ : Λ →* Module.End k V} {π : Λ →* Γ}

/-- Lift a unit pairing from the nondegenerate residual plane. -/
theorem old_unit_pair (red : JetReduction c π f₀ L₀) (e : V ≃ₗ[k] k × k)
    (units : ∀ a, red.ρ a ≠ 0 → IsUnit a)
    (nondeg : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0) :
    ∃ v z : W, f.pair v z = 1 := by
  let x := e.symm (1, 0)
  have hx : x ≠ 0 := by
    intro h
    have he : ((1, 0) : k × k) = 0 := by
      rw [← e.apply_symm_apply (1, 0), show e.symm (1, 0) = 0 from h, map_zero]
    exact one_ne_zero (congrArg Prod.fst he)
  obtain ⟨y, hy⟩ := not_forall.mp (fun h => hx (nondeg x h))
  obtain ⟨v, hv⟩ := red.surj x
  obtain ⟨z, hz⟩ := red.surj y
  have h := units (f.pair v z) (by rw [red.pair, hv, hz]; exact hy)
  exact ⟨(↑h.unit⁻¹ : R) • v, z, (f.smul _ _ _).trans h.unit.inv_val⟩

end Pair

/-- The old action is trivial on the joint kernel. Inertia realizes
a set of scalar actions generating the coefficient ring. -/
structure InertiaActions {k R W Λ Γ H ι : Type*} [Field k] [CommRing R] [StarRing R]
    [Group Γ] [Group Λ] [CommGroup H] [AddCommGroup W] [Module R W] {f : Form R W}
    (A : Λ →* Module.End k (k × k)) (obs : Λ →* H)
    (π : Λ →* Γ) (c : Frobenius.Cochain f Γ ι) where
  trivial : ∀ u : jointKernel A obs, c.L (π u.val) = 1
  S : Set R
  generate : Subring.closure S = ⊤
  scalars : ∀ s ∈ S, ∃ g : Λ, ∀ x, c.L (π g) x = s • x

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
  {R Γ Λ S W V ι Δ S₀ H : Type*} [Group Γ] [Group Λ] [Group Δ] [CommGroup H]
  [CommRing R] [StarRing R] [AddCommGroup W] [Module R W]
local notation "k" => ZMod p.val

variable {f : Translation.Form R W}
  {N : Λ → Filter Λ} {N₀ : Δ → Filter Δ} {A₀ : Sites Δ S₀}
  {O₀ : ∀ v, A₀.D v → Filter (A₀.D v)} {Lold : Δ →* Module.End R W}
  {C : Diagram A₀ Lold N₀ O₀} {χ : Δ →* R}
  {A : Sites Γ S} {c : Frobenius.Cochain f Γ ι} {X : Sources (ZMod p.val) A N}
  (Y : Origin X c C χ)
  [Algebra (ZMod p.val) R] [StarRing (ZMod p.val)] [AddCommGroup V] [Module (ZMod p.val) V]
  {f₀ : Translation.Form (ZMod p.val) V} {L₀ : Λ →* Module.End (ZMod p.val) V}
  (red : JetReduction c X.π f₀ L₀) (e : V ≃ₗ[ZMod p.val] ZMod p.val × ZMod p.val)
  [Fintype ι] [DecidableEq ι] [Finite R]
  {Lbase : Δ →* Module.End (ZMod p.val) V} {C₀ : Diagram A₀ Lbase N₀ O₀}
  (base : Chart.Family red.p (RingHom.ker red.ρ.toRingHom) f χ f₀
    (red.ρ.toMonoidHom.comp χ) C C₀)
  (classes : Classes (RingHom.ker red.ρ.toRingHom) C.differential₀ C.differential₁ Y.x.linear)
  (onto : Function.Surjective Y.π) (compatible : ∀ g, L₀ g = Lbase (Y.π g))
  (nondeg : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0)

include base classes onto compatible nondeg in
theorem old_curve_image (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (π : GQ →* Λ) (hπ : Function.Surjective π) (b : Leaf p ≃ₗ[k] V)
    (act : ∀ g x, L₀ (π g) (b x) = b (residual E p g x))
    {I U : Type*} [Group U] {n : ℕ} [NeZero n] {ν : U →* SwitchRing.Switches I n}
    (J : JetTest (k) R ι ν) (obs : Λ →* H)
    (inertia : InertiaActions (planeAction e L₀) obs X.π c) :
    Function.Surjective (fun u : jointKernel (planeAction e L₀) obs => c.x (X.π u.val)) := by
  obtain ⟨v, z, hz⟩ := old_unit_pair red e (J.units red.ρ) nondeg
  refine lift_joint_kernel (planeAction e L₀) obs X.π c inertia.trivial hz
    inertia.S inertia.generate inertia.scalars (J.nil red.ρ)
    (planeReduction red e) (planeReduction_kernel red e) ?_
  refine curve_joint_on_quotient E p hp hi π hπ (planeAction e L₀) obs (b.trans e) ?_
    (fun g i => planeReduction red e (c.x (X.π g) i))
    (residual_cocycle _ _ c _ (planeReduction_action red e))
    (old_plane_independent Y red e base classes onto compatible nondeg (J.nil red.ρ))
  intro g x
  rw [LinearEquiv.trans_apply, planeAction_apply, act, LinearEquiv.trans_apply]

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.old_unit_pair
#print axioms ECPoints.Conductor.HaarFinite.old_curve_image
