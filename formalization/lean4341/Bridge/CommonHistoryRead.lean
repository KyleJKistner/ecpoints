import Bridge.CommonHistoryPair
import Bridge.HaarFiniteJetHistory
import Bridge.PrimeHistoryReady

/-!
# A common pair reading for any prior record
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8500
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.RetainedSites.Pair

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Statement ECPoints.Curve
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Global.Prime
open ECPoints.Global.Prime.Excision
open ECPoints.Global.RelativeVariety Residues ECPoints.PrimePowerSwitch
open Selmer.ResidualRows
open Selmer.SwitchRing.Frame (form)
open Selmer Selmer.Primitive Selmer.ContinuousFibre Selmer.SwitchRing
open Selmer.SwitchRing.Frame (Two)
open Selmer.SwitchRing.Frame.Arithmetic DualNumber TrivSqZeroExt Matrix
open scoped Classical Fin.CommRing ECPoints.Tate Topology

variable {p : Nat.Primes} {k : ℕ} {I : Type} [Fintype I]
    {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}
    {S : SwitchSource E χ δ} {B : RetainedSites S} (Q : B.Pair)
    (K : Coef.Model p.val (p.val ^ (k+1)))
    {R : Type} [CommRing R] [StarRing R] [Algebra (ZMod p.val) R]
    (σ : R →ₐ[ZMod p.val] ZMod p.val)
    (u : I → R[ε]) (sq : ∀ i, u i ^ 2 = 0) (ch : (p.val : R[ε]) = 0)
    (neg : ∀ i, star (u i).fst = -(u i).fst)
    (supp : SwitchInput.Supported E p (S.fieldInput B.aux) u B.support)

local notation "D" => S.fieldInput B.aux

local notation "A" => Q.prefixAction K σ u sq ch neg supp


local notation "J" => Q.sites
local notation "G" => Higher.diagram E p k S.prime S.good K S.baseline S.lc S.marks S.quiet
local notation "α" => CommonHistory.tests E p k (decode p k χ)

variable (odd : 2 < p.val) [Finite R] {n : ℕ} (nil : RingHom.ker σ.toRingHom ^ n = ⊥)
  (ψ : North.GQ →* R) (hψ : SwitchInput.rawWeight E p (S.fieldInput B.aux) u sq ch = ψ)

local notation "C" => Q.history_source K σ u sq ch neg supp odd nil ψ hψ

open CommonHistory Marked.FieldModel

variable [FiniteDimensional (ZMod p.val) R] {d : ℕ} {b : Fin d → residualH1 E p}
    (W : Source E p B.support (CommonHistory.tests E p k (decode p k χ)) ψ)
    (x : W.Lift σ b)

abbrev moved := Source.Lift.move (C) x

local notation "y" => Q.moved K σ u sq ch neg supp odd nil ψ hψ W x

theorem common_table :
    (A).history odd nil (Q.history_short K) (y).x (J).old = W.table odd (J).old x.x :=
  Source.Lift.move_table (C) odd (J).old x

include Q K sq ch neg supp nil hψ in
theorem common_ready :
    (W.table odd (J).old x.x).Symmetric ∧
      ∀ v, selected (J).marks (J).stage.prior v →
        (W.table odd (J).old x.x).Silent (History.frobenius B.support v.val) := by
  let _ := Q.finite.fintype
  rw [← Q.common_table K σ u sq ch neg supp odd nil ψ hψ W x]
  exact (A).history_ready odd nil (Q.history_short K) (y).x E (action_prime E p _)
    ((J).quiet Q.quiet) (J).old (J).old_set

variable (e : Embeddings)

theorem common_target :
    letI := Q.finite.fintype
    (A).weighted_target odd nil (Q.history_short K) (y).x e =
      History.difference p (W.table odd (J).old x.x)
        Q.left Q.right (weights p e (J).marks.q₀) (weights p e (J).marks.q₁) := by
  let _ := Q.finite.fintype
  rw [(J).history_target (A) odd nil (Q.history_short K) (y).x e Q.quiet,
    Q.common_table K σ u sq ch neg supp odd nil ψ hψ W x]
  rfl

variable {F : Type} [Group F]
  (m : Recording (W.table odd (sitesWithin B.previous B.contains) x.x) F)

theorem common_classes
    {g₀ g₁ : m.Q} (hg₀ : m.descend.Silent g₀) (hg₁ : m.descend.Silent g₁)
    (left : History.Matches m Q.left (weights p e (J).marks.q₀) g₀)
    (right : History.Matches m Q.right (weights p e (J).marks.q₁) g₁) :
    letI := Q.finite.fintype
    (A).weighted_target odd nil (Q.history_short K) (y).x e =
      (m.descend.value g₁ - m.descend.value g₀)ᵀ := by
  let _ := Q.finite.fintype
  exact (Q.common_target K σ u sq ch neg supp odd nil ψ hψ W x e).trans
    (History.difference_of_matches m hg₀ hg₁ left right)

end ECPoints.Conductor.HaarFinite.RetainedSites.Pair
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.common_ready
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.common_target
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.common_classes
