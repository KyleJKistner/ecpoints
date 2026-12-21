import Bridge.PrimeFixedEndpoint
import Bridge.NorthAssembly

/-!
# Restriction and shortness of the signed geometric diagrams

It suffices to retain every place outside the chosen quiet set.
The old residual action is canonical. No compatibility of individually
chosen Tate bases or Kummer decompositions is imposed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6500
namespace ECPoints.Global.NorthBridge.SwitchInput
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

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {ι : Type} (D : SwitchInput E p ι)
  {s : Set Nat.Primes} (i : s ⊆ D.s)
  (kept : ∀ v : D.s, v.val ∉ s → v ∈ D.quiet)

include kept in
theorem kept_p : p ∈ s := by
  by_contra h
  exact D.p_out (kept ⟨p,D.hp⟩ h)

include kept in
theorem omitted : ∀ q ∈ D.s, q ∉ s → Quiet E p q :=
  fun q hq hn => D.hquiet ⟨q,hq⟩ (kept _ hn)

include kept in
theorem kept_good : ∀ q ∉ s, Ramification.Good E q := by
  intro q hq
  by_cases h : q ∈ D.s
  · exact (omitted E p D kept q h hq).good
  · exact D.good q h

theorem action_project {t : Set Nat.Primes} (j : s ⊆ t)
    (hs : Allowed E p s) (ht : Allowed E p t) :
    NorthBridge.action E p ht = (NorthBridge.action E p hs).comp (project j) := by
  apply MonoidHom.ext
  intro g
  obtain ⟨g,rfl⟩ := π_surjective t g
  exact (action_π E p ht g).trans (action_π E p hs g).symm

def kept_action : Representation (ZMod p) (GKS (supQ s)) (Leaf p) :=
  NorthBridge.action E p (allowed_good E p (kept_p E p D kept) (kept_good E p D kept))

variable (K : Coef.Model p.val p.val)
local notation "C" => K.C
local notation "A" => Signed.matrix E p D.hp D.good (C) K.complete D.χ
local notation "G" => Signed.diagram E p D.hp D.good (C) K.complete D.χ D.lc D.M D.quiet

theorem residual_project : Frame.action (A) K.C.ρ = (kept_action E p D kept).comp (project i) :=
  (signed_eq E p D.hp D.good (C) (TateData.coefficient (tateData E p D.hp D.good) (C) K.complete)
    D.χ).trans (action_project E p i _ _)

theorem residual_prime (q : Nat.Primes) :
    (Frame.action (A) K.C.ρ).comp (loc point D.s q) = localRep E p q :=
  signed_at E p D.hp D.good (C) (TateData.coefficient (tateData E p D.hp D.good) (C) K.complete)
    D.χ q

theorem short (v : D.s) : ((G).pos v).u2 = ⊥ ∧ ((G).pos v).u3 = ⊥ := by
  by_cases h : v ∈ D.quiet
  · rw [quiet_residual E p D.hp D.good (C) K.complete D.χ D.lc D.M D.quiet v h]
    exact ⟨rfl,rfl⟩
  · rw [active_residual E p D.hp D.good (C) K.complete D.χ D.lc D.M D.quiet v h]
    exact ⟨rfl,rfl⟩

variable (M : Marks s)

/-- Use the actual residual cochains retained from the top diagram. -/
abbrev smaller : Diagram (sites point M) (kept_action E p D kept) (𝓝) (fun _ => 𝓝) :=
  Excision.restrict point M D.M i (G) (residual_project E p D i kept K)

theorem kept_nested {r : Set Nat.Primes} (j : r ⊆ s)
    (kept' : ∀ v : D.s, v.val ∉ r → v ∈ D.quiet) :
    kept_action E p D kept = (kept_action E p D kept').comp (project j) :=
  action_project E p j _ _

include kept in
theorem silent_omitted (v : D.s) (hv : v.val ∉ s) : (G).pos v = Positive.silent _ _ :=
  quiet_residual E p D.hp D.good (C) K.complete D.χ D.lc D.M D.quiet v (kept v hv)

theorem active (v : D.s) :
    (∀ g, ν D.ψ ((sites point D.M).loc v g) = 1) ∨ (G).pos v = Positive.silent _ _ := by
  by_cases h : v ∈ D.quiet
  · exact Or.inr (quiet_residual E p D.hp D.good (C) K.complete D.χ D.lc D.M D.quiet v h)
  · exact Or.inl (D.fixed v h)

variable [Fintype ι] (m : ℕ)
local notation "Q" => fixedDiagram E p D.hp D.good (C) K.complete D.χ D.lc D.M D.quiet m
  D.ψ D.lcψ D.fixed

include kept in
theorem baseline_omitted (v : D.s) (hv : v.val ∉ s) : (Q).base.pos v = Positive.silent _ _ :=
  quiet_base E p D.hp D.good (C) K.complete D.χ D.lc D.M D.quiet m D.ψ D.lcψ D.fixed v
    (kept v hv)

end ECPoints.Global.NorthBridge.SwitchInput

#print axioms ECPoints.Global.NorthBridge.SwitchInput.residual_project
#print axioms ECPoints.Global.NorthBridge.SwitchInput.short
#print axioms ECPoints.Global.NorthBridge.SwitchInput.active
#print axioms ECPoints.Global.NorthBridge.SwitchInput.baseline_omitted
