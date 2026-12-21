import Bridge.NorthHistoryLift

/-!
# The old finite quotient and sampling field attached to admissible pairs

No precision is supplied to the recording. The proof of compatibility
of the positive diagrams can be obtained at precision one and is
proof-irrelevant at every other precision.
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

namespace OldLift

variable {α lc B r odd K j T hj σ u sq ch neg off}
  (X : OldLift α lc B r odd K j T hj σ u sq ch neg off)
local notation "short₀" => Position.short (pos₀)
  (SwitchInput.Sample.data (prescriptionSample α lc B r odd K (m := 1) Nat.one_pos))

abbrev recording :=
  Prefix.Action.observation (act₀) odd nil (short₀) X.x (old₀) (dir₀)

abbrev sampling :=
  Prefix.Action.sampling (act₀) odd nil (short₀) X.x (old₀) (dir₀)

local notation "rec₀" => recording nil X
local notation "F₀" => sampling nil X

theorem ready :
    Finite (rec₀).Q ∧ LC₁ (𝓝) (rec₀).π ∧ (rec₀).descend.Symmetric := by
  refine ⟨Prefix.Action.observation_finite (act₀) odd nil (short₀) X.x (old₀) (dir₀),
    Prefix.Action.observation_lc (act₀) odd nil (short₀) X.x (old₀) (dir₀),?_⟩
  exact Position.history_symmetric (pos₀)
    (prescriptionSample α lc B r odd K (m := 1) Nat.one_pos).data
    σ u sq ch neg (supp₀) nil X.x (old₀) (map₀) (rec₀)

theorem degree :
    let d := Module.finrank (ZMod p) (GlobalSelmer (G₀))
    finrank ℚ (F₀).K ≤ Nat.card (History.LinearGroup p) * p.val ^ Nat.card T *
      Nat.card R ^ (2 * d + d ^ 2) := by
  have h := Prefix.Action.field_bound (act₀) odd nil (short₀) X.x (old₀) (dir₀)
  rw [Nat.card_fin] at h
  exact h

theorem contains : (tateRoot p.val : ℂ) ∈ (F₀).K :=
  Prefix.Action.field_contains (act₀) odd nil (short₀) X.x (old₀) (dir₀)

theorem unramified (q : Nat.Primes) (hq : q ∉ (window₀).base)
    (i : qbar →+* Qpbar q) (g : GQp q) (hg : g ∈ North.inertia q) :
    resQ i g ∈ GK (F₀).K :=
  Prefix.Action.field_unramified (act₀) odd nil (short₀) X.x (old₀) (dir₀) q hq i g hg

end OldLift
end PrimeSwitch
end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.OldLift.ready
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.OldLift.degree
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.OldLift.contains
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.OldLift.unramified
