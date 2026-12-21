import Bridge.HaarFiniteJetSites
import Bridge.PrimeHistoryAction
import Bridge.NorthKummer

/-!
# Comparison with the corrected table on the old support

The enlarged diagram carries the actual residual action of the curve.
The site equality for the old finite set identifies its weighted
target with the value difference on the earlier group.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.JetSites

open ECPoints.Global ECPoints.Global.Prime ECPoints.Global.NorthBridge
open ECPoints.Global.Prime.Excision Marked.FieldModel
open Selmer ContinuousFibre ResidualRows ProjectiveTables SwitchRing.Frame
open scoped Classical Topology ECPoints.Tate

variable {p : Nat.Primes} (J : JetSites p)
  {E : WeierstrassCurve ℚ} [E.IsElliptic] {hs : Allowed E p J.enlarged}
  {R : Type} [CommRing R] [Algebra (ZMod p.val) R] [StarRing R]
  [StarRing (ZMod p.val)] [TrivialStar (ZMod p.val)]
  {G : Diagram (Prime.sites point J.marks) (NorthBridge.action E p hs) (𝓝) (fun _ => 𝓝)}
  {σ : R →ₐ[ZMod p.val] ZMod p.val}
  (B : Prefix.Action point J.stage G σ) [Finite R] [FiniteDimensional (ZMod p.val) R]
  (odd : 2 < p.val) {n : ℕ} (nil : RingHom.ker σ.toRingHom ^ n = ⊥)
  (short : Constants.Short G (form (ZMod p.val)) (character (J.keep J.hp)))
  {d : Type} (x : OldContinuous.Columns B.diagram d)
  [Fintype d] [Fintype J.enlarged] (e : Embeddings)
  (quietAt : ∀ q, q ∈ J.previous ∨ q = J.left ∨ q = J.right → Quiet E p q)

include quietAt in
theorem history_target :
    B.weighted_target odd nil short x e =
      History.difference p (B.history odd nil short x J.old)
        J.left J.right (weights p e J.marks.q₀) (weights p e J.marks.q₁) :=
  B.weighted_history odd nil short x e E (action_prime E p hs) (J.quiet quietAt)
    J.old J.old_set

variable [DecidableEq d] [DecidableEq J.enlarged]
  (fix : J.stage.Matched e)
  (dims : ∀ v, Module.finrank (ZMod p.val)
    (HAt (Prime.sites point J.marks) (NorthBridge.action E p hs) (fun _ => 𝓝) v) ≤
    2 * Module.finrank (ZMod p.val) (positiveAt G v))

local notation "T" => B.table odd nil short x
local notation "P" => B.record odd nil short x
local notation "dir" => B.weighted_dir odd nil short x e

include quietAt fix dims in
theorem history_endpoint (basis : GlobalBasis G (B.lifted x))
    (good : Constants.Fixed G (Read.sectionJet (ZMod p.val) R)
      ((Jet.L (T).descend (dir)).comp (T).π)) :
    letI := JetRing.maximal_alg σ
    ActionSwitch.Endpoint
      (Constants.jet_diagram G (Read.inc (ZMod p.val) R) (P).lc (dir) good)
      (Jet.form (form R)) ((P).trace point (J.keep J.hp) odd) (JetRing.m σ.toRingHom)
      (B.columns x) (History.difference p (B.history odd nil short x J.old)
        J.left J.right (weights p e J.marks.q₀) (weights p e J.marks.q₁)) := by
  rw [← J.history_target B odd nil short x e quietAt]
  exact B.weighted_endpoint odd nil short x e E (action_prime E p hs)
    (J.quiet quietAt) fix dims basis good

end ECPoints.Conductor.HaarFinite.JetSites

#print axioms ECPoints.Conductor.HaarFinite.JetSites.history_target
#print axioms ECPoints.Conductor.HaarFinite.JetSites.history_endpoint
