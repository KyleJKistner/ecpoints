import Bridge.PowerFamily
import Bridge.PrimeFixedRestrict

/-!
# Short positive complexes for every primitive exponent

This is a direct consequence of the actual residual charts in PowerFamily.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 175000
namespace ECPoints.Global.NorthBridge.Higher

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame
open Selmer.SwitchRing.Frame.Arithmetic (TateData baseline ν total)
open Function Topology ECPoints.PrimePowerSwitch

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (a : ℕ) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  (K : Coef.Model p.val (p.val ^ (a+1)))
  (χ : Additive (GKS (supQ s)) →+ Fin (p.val ^ (a+1)))
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

local notation "D₀" => tateData E p hp good
local notation "P" => unramifiedPoints E s
local notation "R" => GKS (supQ s)
local notation "nS" => p.val^(a+1)
local notation "N₀" => (rfl : p.val^(a+1) = p.val^(a+1))
local notation "C" => K.C
local notation "T" => Core p.val (p.val^a) (nS) (P)
local notation "M₀" => tupleOrder (C) (D₀) (N₀) K.primitive (P)
local notation "rot" => tupleOrder_spec (C) (D₀) (N₀) K.primitive
local notation "plain₀" => plain (C) (D₀) (N₀) K.primitive K.complete (rot)
local notation "f" => coefficient (D₀) (C) K.complete

local notation "D" => data E p a hp good K χ lc
local notation "A₀" => matrix E p a hp good K χ
local notation "dᵤ" => multiplier E p a hp good K
local notation "u" => frame E p a hp good K χ lc
local notation "ρ₀" => act E p a hp good K χ lc

open Filter Boundary ContinuousFibre Normalize
open scoped Classical

variable (M : Prime.Marks s)
local notation "B₀" => Prime.sites NorthBridge.point M
local notation "d₀" => multiplier E p a hp good K
local notation "X₀" => chart E p a hp good K χ lc
variable (quiet : Set s)
local notation "G₀" => diagram E p a hp good K χ lc M quiet
local notation "R₀" => chartResidual E p a hp good K χ lc M
local notation "F₀" => chartBase E p a hp good K χ lc M

variable [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (ψ : ι → Additive (GKS (supQ s)) →+ Fin (p.val^(a+1)))
  (lcψ : ∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g)))
  (fixed : ∀ v ∉ quiet, ∀ g, ν ψ ((Prime.sites NorthBridge.point M).loc v g) = 1)
  {m : ℕ} (hm : 0 < m)
local notation "Q₀" => fixedDiagram E p a hp good K χ lc M quiet m ψ lcψ fixed

variable (hquiet : ∀ v ∈ quiet, Quiet E p v.val)


local notation "Y" => computedSites E p a hp good K χ lc M quiet ψ lcψ fixed hm hquiet
    (fun v _ => pair_at E p a hp good K χ lc (Subtype.val v) m hm)

open ECPoints.Global.Prime.Excision

omit [StarRing (ZMod p)] [TrivialStar (ZMod p)] in
theorem residual_short (v : s) : ((G₀).pos v).u2 = ⊥ ∧ ((G₀).pos v).u3 = ⊥ := by
  by_cases h : v ∈ quiet
  · rw [quiet_residual E p a hp good K χ lc M quiet v h]
    exact ⟨rfl,rfl⟩
  · rw [active_residual E p a hp good K χ lc M quiet v h]
    exact ⟨rfl,rfl⟩

include ψ lcψ fixed hm hquiet in
theorem chart_short :
    Constants.Short (G₀) (form (ZMod p)) (Prime.character hp) := by
  let := M₀
  rw [← small E p a hp good K]
  exact Constants.of_family NorthBridge.point M (G₀)
    (WeilTower.Family.charts (Y))
    (fun v => (residual_short E p a hp good K χ lc M quiet v).1)
    (fun v => (residual_short E p a hp good K χ lc M quiet v).2)
end ECPoints.Global.NorthBridge.Higher
#print axioms ECPoints.Global.NorthBridge.Higher.chart_short
