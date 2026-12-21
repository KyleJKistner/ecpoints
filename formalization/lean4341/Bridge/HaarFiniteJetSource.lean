import Bridge.HaarFiniteJetSigns
import Bridge.HaarFiniteRealizedSource
import Bridge.PrimeSupport

/-!
# Signed observations on an old arithmetic support

Only the ramification of the selected earlier characters must lie in
the smaller support. The witnesses for their nonzero residue values
are absolute inertia elements at quiet primes.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Statement ECPoints.Curve
open ECPoints.Global ECPoints.Global.RelativeVariety Residues ECPoints.Global.NorthBridge
open Selmer Selmer.Primitive ECPoints.PrimePowerSwitch
open scoped Classical Fin.CommRing ECPoints.Tate Topology

variable {p : Nat.Primes} {k : ℕ} {I T : Type}
    {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}

def InertiaWitnesses (E : WeierstrassCurve ℚ) [E.IsElliptic] (δ : T → ProfileChar p k) : Prop :=
  ∀ i, ∃ q, Quiet E p q ∧ ∃ g ∈ North.inertia q,
    δ i (North.loc q g) = Multiplicative.ofAdd 1 ∧
    ∀ j, j ≠ i → δ j (North.loc q g) = 1

namespace SwitchSource

variable (S : SwitchSource E χ δ) (u : T → I) {s : Set Nat.Primes}
  (sub : s ⊆ S.sites)
  (θ : T → Additive (GKS (supQ s)) →+ Fin (p.val ^ (k + 1)))
  (actual : ∀ i, Higher.absolute p k (θ i) = decode p k (δ (u i)))

theorem value_apply (i : T)
    (e : Higher.absolute p k (θ i) = decode p k (δ (u i))) (w : North.GQ) :
    θ i (.ofMul (π s w)) = (coord p k).symm (δ (u i) w).toAdd := by
  change Higher.absolute p k (θ i) (.ofMul w) = decode p k (δ (u i)) (.ofMul w)
  rw [e]

include actual in
theorem signed_read (g : GKS (supQ S.sites)) (i : T) :
    (signedValues θ (Prime.project sub g)).toAdd i =
      ((SwitchRing.Frame.Arithmetic.ν S.changeBy g).toAdd (u i)).val := by
  refine signedValues_read θ S.changeBy u (Prime.project sub) ?_ g i
  intro a t
  obtain ⟨w, rfl⟩ := π_surjective S.sites a
  rw [show Prime.project sub (π S.sites w) = π s w from π_projection sub w]
  exact (value_apply u θ t (actual t) w).trans
    (value_apply id S.changeBy (u t) (δ := δ) (S.actual (u t)) w).symm

include actual in
theorem signed_isolated {V : Type*} [AddCommGroup V] [Module (ZMod p.val) V]
    (L : GKS (supQ s) →* Module.End (ZMod p.val) V)
    (b : Leaf p ≃ₗ[ZMod p.val] V)
    (act : ∀ g x, L (π s g) (b x) = b (residual E p g x))
    (wit : InertiaWitnesses E (δ ∘ u)) :
    IsolatedValues L (signedValues θ) := by
  apply signedValues_isolated
  intro i
  obtain ⟨q, hq, g, hg, hi, hj⟩ := wit i
  let a := North.loc q g
  have val (j : T) : θ j (.ofMul (π s a)) = (coord p k).symm (δ (u j) a).toAdd :=
    value_apply u θ j (actual j) a
  refine ⟨π s a, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := b.surjective y
    rw [act, show residual E p a = 1 from Record.residual_unram E p q hq.away hq.good hg,
      Module.End.one_apply, Module.End.one_apply]
  · rw [val, show δ (u i) a = Multiplicative.ofAdd 1 from hi]
    exact map_one _
  · intro j h
    rw [val, show δ (u j) a = 1 from hj j h]
    exact map_zero _

theorem signed_observation {V : Type*} [AddCommGroup V] [Module (ZMod p.val) V]
    (L : GKS (supQ s) →* Module.End (ZMod p.val) V)
    (b : Leaf p ≃ₗ[ZMod p.val] V)
    (act : ∀ g x, L (π s g) (b x) = b (residual E p g x))
    (cont : ∀ i, IsLocallyConstant (δ (u i)))
    (supp : ∀ i q, IsRamifiedAt q (δ (u i)) → q ∈ s)
    (wit : InertiaWitnesses E (δ ∘ u)) :
    ∃ obs : GKS (supQ s) →* Multiplicative (T → ZMod p.val),
      (∀ g i, (obs (Prime.project sub g)).toAdd i =
        ((SwitchRing.Frame.Arithmetic.ν S.changeBy g).toAdd (u i)).val) ∧
      IsolatedValues L obs := by
  have rest (i : T) : Higher.Factors p k (decode p k (δ (u i))) s :=
    factors_on (δ (u i)) (cont i) (fun q hq hr => hq (supp i q hr))
  choose φ _lc hφ using rest
  exact ⟨signedValues φ, signed_read S u sub φ hφ, signed_isolated u φ hφ L b act wit⟩

end SwitchSource

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.SwitchSource.signed_read
#print axioms ECPoints.Conductor.HaarFinite.SwitchSource.signed_isolated
#print axioms ECPoints.Conductor.HaarFinite.SwitchSource.signed_observation
