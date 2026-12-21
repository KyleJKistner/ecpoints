import Bridge.SignedTowerTests
import Bridge.ProcyclicSites

/-!
# Identifying the infinite conditions at every retained prime

This is the exact archived baseline appearing in the simultaneous
presentation. The same local Kummer test works at active and quiet
places and at all specializations, even when the switch is nontrivial.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7800
set_option synthInstance.maxHeartbeats 180000

namespace ECPoints.Global.NorthBridge.Signed
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.PadicChart
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Function Filter Topology Boundary ContinuousFibre Normalize

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
  (complete : Complete C.π) (χ : Additive (GKS (supQ s)) →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

local notation "D₀" => tateData E p hp good
local notation "P" => unramifiedPoints E s
local notation "D" => data E p hp good C complete χ lc
local notation "u" => frame E p hp good C complete χ lc
local notation "A₀" => matrix E p hp good C complete χ
local notation "ρ₀" => act E p hp good C complete χ lc
local notation "d₀" => multiplier E p hp good C complete
local notation "X₀" => chart E p hp good C complete χ lc

open Tower FibreSubgroup
variable (M : Prime.Marks s) (quiet : Set s)
  [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (ψ : ι → Additive (GKS (supQ s)) →+ Fin p.val)
  (lcψ : ∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g)))
  (fixed : ∀ v ∉ quiet, ∀ g, ν ψ ((Prime.sites NorthBridge.point M).loc v g) = 1)
  {m : ℕ} (hm : 0 < m) (hquiet : ∀ v ∈ quiet, Quiet E p v.val)
  (e : ι → Fin p.val)

local notation "c₀" => signedCompatible E p hp good C complete χ lc
local notation "Y₀" => signedGroup E p hp good C complete χ lc
local notation "A₁" => atLevel C (A₀) (ν ψ) m
local notation "A₂" => atResidue C (A₀)
local notation "Δ" => geometricLayers (c₀) (A₁) (A₂)
local notation "H₀" => switched E p hp good C complete χ lc ψ e m
local notation "B₀" => Prime.sites NorthBridge.point M
local notation "Q₀" => fixedDiagram E p hp good C complete χ lc M quiet m ψ lcψ fixed
local notation "S₀" => computedSites E p hp good C complete χ lc M quiet ψ lcψ fixed hm hquiet
local notation "π₀" => C.prime (TateData.prime D₀) (TateData.size D₀)


abbrev siteBaseline : Baseline (Q₀) (Δ) := by
  letI := tupleModule C (D₀).prime (P)
  exact GeometricPlaces.baseline (red := transition C hm (A₀) (ν ψ) (d₀) (π₀))
    (c₀) (A₁) (A₂) (WeilTower.Family.places (S₀)) (WeilTower.Family.charts (S₀))

local notation "B" => siteBaseline E p hp good C complete χ lc M quiet ψ lcψ fixed hm hquiet

variable (v : s)
local notation "j" => Prime.loc NorthBridge.point s v.val
local notation "ξ" => localChar p (total χ ψ e) v.val
local notation "U" => Twist.localU E p v.val (ξ)
local notation "ι₀" => localMap E p v.val s


theorem active_mem (hv : v ∉ quiet)
    (z : cycles ((primaryAction (c₀)).comp (j)) (𝓝)) :
    (boundaries _ _).mkQ z ∈ (B).retained v (fixed v hv) ↔
      Principal (U) (fun g => (ι₀) (z.val g).val) := by
  let := tupleModule C (D₀).prime (P)
  let X := ((X₀) v.val).points (D) (u) (A₀) (ρ₀)
  let Y := X.data (c₀) (C.digits (π₀))
  have eq : (B).retained v (fixed v hv) = Y.infinite := by
    change ((S₀) v).retained = Y.infinite
    unfold computedSites
    simp only [dite_eq_right hv]
    rfl
  rw [eq,fixed_char p χ ψ e v.val (fixed v hv)]
  exact Y.mem_infinite z

theorem retained_mem (odd : 2 < p.val)
    (z : cycles ((H₀).comp (j)) (𝓝)) :
    (boundaries _ _).mkQ z ∈ (B).places (character C.root e) v ↔
      Principal (U) (fun g => (ι₀) (z.val g).val) := by
  by_cases hv : v ∈ quiet
  · exact quiet_principal E p hp good C complete χ lc ψ m e v.val
      lcψ odd (hquiet v hv) _ z
  · exact TowerTests.fixed_test (B) (character C.root e) v (fixed v hv)
      (fun a => Principal (U) (fun g => (ι₀) (a g).val))
      (active_mem E p hp good C complete χ lc M quiet ψ lcψ fixed hm hquiet e v hv) z

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.siteBaseline
#print axioms ECPoints.Global.NorthBridge.Signed.active_mem
#print axioms ECPoints.Global.NorthBridge.Signed.retained_mem
