import Bridge.NorthColumnSwitch
import Bridge.NorthHistoryPairs
import Bridge.NorthHistoryReady
import Bridge.PrimeHistoryModel

/-!
# Old lifts for testing a prime switch

This object is independent of the finite precision. Its first field is
a tuple of cycles on the earlier diagram. The second identifies their
residual classes, so no new residual basis is selected.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6500
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical

open Selmer.ContinuousFibre
open ECPoints.Curve ECPoints.Global.NorthBridge Selmer.ResidualRows
open Selmer.Frobenius DualNumber TrivSqZeroExt
open scoped Selmer.Pairing ECPoints.Tate

open Selmer.ProjectiveTables ScalarRealization.Compact
attribute [local instance] JetRing.finite TraceExtension.dual_finite



open ECPoints.Global.Prime Selmer.SwitchRing.Frame.Arithmetic Signed
open Selmer.SwitchRing Selmer.SwitchRing.Frame Normalize Matrix
attribute [local instance] jet_free jet_finite

open ECPoints.Global.Prime.Excision



open Additive SwitchInput

namespace PrimeSwitch
attribute [local instance] SwitchInput.fs

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (α : Additive North.GQ →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => α (ofMul g)))
  (B : Pairs E p (retained p α E) ι) (r : ι) (odd : 2 < p.val)
  (K : Coef.Model p.val p.val) {m : ℕ} (hm : 0 < m)

local notation "D" => input α lc B r


local notation "Y" => prescriptionSample α lc B r odd K hm

variable [Nontrivial ι] (j : ι) (T : Set ι) (hj : j ∉ T)
  {R : Type} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  [Finite R] [FiniteDimensional (ZMod p) R]
  (σ : R →ₐ[ZMod p] ZMod p)
  (u : ι → R[ε]) (sq : ∀ a, u a ^ 2 = 0) (ch : (p.val : R[ε]) = 0)
  (neg : ∀ a, star (u a).fst = -(u a).fst)
  (off : ∀ a, a ∉ T → (u a).fst = 0)
  {l : ℕ} (nil : RingHom.ker σ.toRingHom ^ (l+1) = ⊥)
  (eps : u j = ε) (other : ∀ a, a ≠ j → (u a).snd = 0)

local notation "pos₀" => Pairs.Window.at_switch j T hj α lc B r
local notation "supp₀" => Pairs.Window.allowed j T hj α lc B r u off
local notation "θ" => Read.scalarMap (K.C.residue hm) u sq ch


local notation "act₀" => Position.action (pos₀) σ u sq ch neg (supp₀) K
local notation "window₀" => Pairs.Window.at_indices B j T hj
local notation "old₀" => Pairs.Window.historyPrimes (window₀)
local notation "map₀" => Pairs.Window.history_map (window₀) (p_mem p α E)
local notation "dir₀" => Pairs.Window.directions j T hj α lc B r K σ u sq ch neg off
local notation "G₀" => SwitchInput.residualDiagram E p (D) K
local notation "I₀" => Fin (Module.finrank (ZMod p) (GlobalSelmer (G₀)))

structure OldLift where
  x : OldContinuous.Columns ((act₀).diagram) (I₀)
  agrees : Position.Given (pos₀)
    (b := Prime.basis point (D).hp (D).M (G₀) odd (Set.toFinite (D).s))
    σ u sq ch neg (supp₀) x

include nil eps other in
theorem old_lift_iff :
    (Y).Δ.map (Read.oldMap (K.C.residue hm) u sq ch) = 0 ↔
      Nonempty (OldLift α lc B r odd K j T hj σ u sq ch neg off) := by
  rw [Position.old_iff (pos₀) (Y).data σ u sq ch neg (supp₀) nil eps other]
  exact ⟨fun ⟨x,hx⟩ => ⟨⟨x,hx⟩⟩,fun ⟨z⟩ => ⟨z.x,z.agrees⟩⟩

end PrimeSwitch
end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.old_lift_iff
