import Bridge.NorthColumnSample
import Bridge.NorthColumnPosition
import Bridge.NorthJoinedCriterion

/-!
# Prescribing a mixed coefficient for an actual admissible family

Choose one finite-precision presentation before the prefix or the
test ring. The same matrix presents every specialization and admits
the two-sided Frobenius test for each successive prefix. The old
zero hypothesis is an equality of matrices over the old ring.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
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

abbrev prescriptionSample := SwitchInput.sample E p (D) odd K hm

local notation "Y" => prescriptionSample α lc B r odd K hm

theorem specializes (a : ι → Fin p.val) :
    let Yₐ := (Y).Δ.map (specialize (K.C.reduced_root m) a)
    Yₐᴴ = -Yₐ ∧ Yₐ.map (K.C.residue hm) = 0 ∧
      Presents E p K (changed α B a) m Yₐ := by
  rw [← changed_eq α lc B r]
  exact (Y).all a

variable [Nontrivial ι] (j : ι) (T : Set ι) (hj : j ∉ T)
  {R : Type} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  [Finite R] [FiniteDimensional (ZMod p) R]
  (σ : R →ₐ[ZMod p] ZMod p)
  (u : ι → R[ε]) (sq : ∀ a, u a ^ 2 = 0) (ch : (p.val : R[ε]) = 0)
  (neg : ∀ a, star (u a).fst = -(u a).fst)
  (off : ∀ a, a ∉ T → (u a).fst = 0)
  {l : ℕ} (nil : RingHom.ker σ.toRingHom ^ (l+1) = ⊥)
  (zero : (prescriptionSample α lc B r odd K hm).Δ.map (Read.oldMap (K.C.residue hm) u sq ch) = 0)
  (eps : u j = ε) (other : ∀ a, a ≠ j → (u a).snd = 0)

local notation "pos₀" => Pairs.Window.at_switch j T hj α lc B r
local notation "supp₀" => Pairs.Window.allowed j T hj α lc B r u off
local notation "θ" => Read.scalarMap (K.C.residue hm) u sq ch

abbrev frobeniusDifference :=
  letI := (D).fs
  Position.coefficient (pos₀) (Y).data σ u sq ch neg (supp₀) zero nil

local notation "Z" => frobeniusDifference α lc B r odd K hm j T hj σ u sq ch neg off nil zero

include eps other in
theorem comparison :
    Transfer.Step (RingHom.ker σ.toRingHom) (Z) (Joined.slope ((Y).Δ.map (θ))) := by
  let := (D).fs
  exact (Joined.comparison nil
    (Position.path (pos₀) (Y).data σ u sq ch neg (supp₀) nil zero eps other)).2

include eps other in
theorem prescribe_iff (H : Matrix _ _ R)
    (ann : ∀ t ∈ RingHom.ker σ.toRingHom, ∀ a b, t * H a b = 0) :
    (Y).Δ.map (θ) = Pairing.deform 0 H ↔ (Z) = H := by
  let := (D).fs
  exact Position.prescribe_iff (pos₀) (Y).data σ u sq ch neg (supp₀) nil zero eps other H ann

include eps other in
theorem leading {k : ℕ} (order : ∀ a b, (Z) a b ∈ RingHom.ker σ.toRingHom ^ k) :
    ∀ a b, (((Y).Δ.map (θ)) a b).snd - (Z) a b ∈ RingHom.ker σ.toRingHom ^ (k+1) :=
  Joined.leading (comparison α lc B r odd K hm j T hj σ u sq ch neg off nil zero eps other) order

end PrimeSwitch
end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.specializes
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.comparison
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.prescribe_iff
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.leading
