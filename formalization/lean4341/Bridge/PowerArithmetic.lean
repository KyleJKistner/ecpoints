import Bridge.PowerMatrices
import Bridge.PowerPulled
import Bridge.PowerIntegral

/-!
# The arithmetic group-ring presentation at every prime-power order

Use actual local Kummer conditions on a finite support, with a silent
marked site. The switching characters may vary at the quiet sites and
must restrict trivially at the others. No matrix data are inputs.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8650
set_option synthInstance.maxHeartbeats 245000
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

open Filter
open scoped Classical

variable (M : Prime.Marks s)
variable (quiet : Set s)
local notation "G₀" => diagram E p a hp good K χ lc M quiet

variable [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (ψ : ι → Additive (GKS (supQ s)) →+ Fin (p.val^(a+1)))
  (lcψ : ∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g)))
  (fixed : ∀ v ∉ quiet, ∀ g, ν ψ ((Prime.sites NorthBridge.point M).loc v g) = 1)

variable (hquiet : ∀ v ∈ quiet, Quiet E p v.val)
  (odd : 2 < p.val) [fs : Fintype s]


open OAI.NumberTheory.RankCircuits.XL
open Selmer.Duality Selmer.ResidualRows
local notation "size₀" => Module.finrank (ZMod p) (GlobalSelmer (G₀))
local notation "β" => pulled p a χ ψ

include lcψ fixed hquiet fs in
theorem geometric (h₀ : M.q₀ ∈ quiet) :
    Geometric E p a K (β) (size₀) odd :=
  integral E p a K (β) (size₀) odd
    (fun _ hm => matrices E p a hp good K χ lc M quiet ψ lcψ fixed hm hquiet odd h₀)
    (pulled_lc p a χ lc ψ lcψ)

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.geometric
