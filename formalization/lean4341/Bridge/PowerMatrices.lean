import Bridge.PowerFamily
import Bridge.PowerAbsolute
import Bridge.NorthScalar

/-!
# Simultaneous presentation of the actual relative Selmer duals

Over the finite group ring at any prescribed precision, every
specialization presents the reduction of the corresponding absolute
Selmer dual into ℚₚ/ℤₚ. The same size applies to all precisions and
all switch labels.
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
  (odd : 2 < p.val) [fs : Fintype s]


open OAI.NumberTheory.RankCircuits.XL
open Selmer.Duality Selmer.ResidualRows
open ECPoints.RelativeTwist (kernel)
local notation "B" => kernel (pow_succ p.val a)
local notation "size₀" => Module.finrank (ZMod p) (GlobalSelmer (G₀))
local notation "β" => pulled p a χ ψ

include lcψ fixed hquiet odd fs in
theorem matrices (h₀ : M.q₀ ∈ quiet) :
    Matrices E p a K (β) hm (size₀) := by
  let := M₀
  have bound : m ≤ (nS).totient * (m+1) :=
    (Nat.le_succ m).trans (Nat.le_mul_of_pos_left _
      (Nat.totient_pos.mpr (pow_pos p.property.pos _)))
  obtain ⟨_,data₁,W,_,sk,red,all₁⟩ :=
    family E p a hp good K χ lc M quiet ψ lcψ fixed hm hquiet odd m bound h₀
  refine ⟨W,sk,red,fun e => ?_⟩
  obtain ⟨_,comp,_,⟨iso⟩⟩ := all₁ e
  let Yₑ := W.map (specialize ((C).reduced_root m) e)
  refine ⟨map_skew p a K W sk e,?_,?_⟩
  · change Yₑ.map ((C).residue hm) = 0
    calc
      _ = W.map (((C).residue hm).comp (specialize ((C).reduced_root m) e)) := rfl
      _ = 0 := by rw [comp,red]
  · let Z := RelativeTwist.sel (B) E p ((β) e)
    let := RelativeTwist.selModule E p a ((β) e) K
    let := Characters.contragredient p.val K.A Z
    let _ : Module K.A (Coker Yₑ) := Module.compHom (Coker Yₑ) ((C).fJ m)
    have mid := dualEquiv E p a hp good K χ lc M quiet ψ lcψ fixed hm hquiet e odd
      (Pruefer p.val) ((C).π ^ m)
    exact ⟨(iso.trans mid).trans (Characters.finiteDualEquiv p.val K.A Z ((C).π ^ m))⟩

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.matrices
