import Bridge.ProcyclicPositive
import Bridge.NorthSystem
import Bridge.SignedSite

/-!
# The complete family of local signed sites

Quiet primes are certified using the original residual Frobenius,
independently of the baseline and the switch characters. At all other
primes the active chart uses the same decomposition at both levels.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 250000

namespace ECPoints.Global.NorthBridge.Signed
open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Function Filter Topology Boundary ContinuousFibre Normalize
open scoped Classical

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

variable (M : Prime.Marks s)
local notation "B₀" => Prime.sites NorthBridge.point M
local notation "d₀" => multiplier E p hp good C complete
local notation "X₀" => chart E p hp good C complete χ lc

variable (quiet : Set s)
local notation "G₀" => diagram E p hp good C complete χ lc M quiet
local notation "R₀" => chartResidual E p hp good C complete χ lc M
local notation "F₀" => chartBase E p hp good C complete χ lc M

variable [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (ψ : ι → Additive (GKS (supQ s)) →+ Fin p.val)
  (lcψ : ∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g)))
  (fixed : ∀ v ∉ quiet, ∀ g, ν ψ ((Prime.sites NorthBridge.point M).loc v g) = 1)
  {m : ℕ} (hm : 0 < m)
local notation "Q₀" => fixedDiagram E p hp good C complete χ lc M quiet m ψ lcψ fixed


noncomputable def quietSite (v : s) (hv : v ∈ quiet) (h : Quiet E p v.val) :
    letI := tupleModule C (D₀).prime (P)
    ComputedSite C hm (A₀) (ν ψ) (d₀) (Q₀) (G₀) (D) (u) (ρ₀) v
      (if v.val.val = p.val then 1 else 0) := by
  letI := tupleModule C (D₀).prime (P)
  rw [ite_eq_right (show v.val.val ≠ p.val from fun e => h.away (Subtype.ext e))]
  exact zero_site C hm (A₀) (ν ψ) (d₀) (Q₀) (G₀) (D) (u) (ρ₀) v
    (quiet_base E p hp good C complete χ lc M quiet m ψ lcψ fixed v hv)
    (quiet_residual E p hp good C complete χ lc M quiet v hv)
    (quiet_no_fixed E p hp good C complete χ M v h)

noncomputable def computedSites (hquiet : ∀ v ∈ quiet, Quiet E p v.val) :
    letI := tupleModule C (D₀).prime (P)
    ∀ v : s, ComputedSite C hm (A₀) (ν ψ) (d₀) (Q₀) (G₀) (D) (u) (ρ₀) v
      (if v.val.val = p.val then 1 else 0) := by
  letI := tupleModule C (D₀).prime (P)
  intro v
  by_cases hv : v ∈ quiet
  · exact quietSite E p hp good C complete χ lc M quiet ψ lcψ fixed hm v hv (hquiet v hv)
  · exact computedSite E p hp good C complete χ lc M hm (ν ψ) (Q₀) (G₀) v (fixed v hv)
      (active_base E p hp good C complete χ lc M quiet m ψ lcψ fixed v hv)
      (active_residual E p hp good C complete χ lc M quiet v hv)

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.quietSite
#print axioms ECPoints.Global.NorthBridge.Signed.computedSites
