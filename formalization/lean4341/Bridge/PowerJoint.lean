import Bridge.PowerMatrices
import Bridge.PowerConstant

/-!
# Arithmetic finite families with intrinsic residual dimension

The residual dimension is that of the actual absolute residual
Selmer group for the baseline. This group is common to all labels.
The finite presentations apply at all positive precisions.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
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

variable (hquiet : ∀ v ∈ quiet, Quiet E p v.val)
  (odd : 2 < p.val) [fs : Fintype s]

open OAI.NumberTheory.RankCircuits.XL
open Selmer.ResidualRows
local notation "α₀" => absolute p a χ
local notation "β₀" => pulled p a χ ψ

omit [StarRing (ZMod p)] [TrivialStar (ZMod p)] fs in
theorem absolute_injective :
    Injective (absolute p a (s := s)) := by
  have hs : Surjective (MonoidHom.toAdditive (π s)) := π_surjective s
  exact fun _ _ he => (AddMonoidHom.cancel_right hs).mp he

omit [StarRing (ZMod p)] [TrivialStar (ZMod p)] [DecidableEq ι] fs in
theorem distinct (inj : Injective (total χ ψ)) : Injective (β₀) :=
  (absolute_injective p a (s := s)).comp inj

def Joint (α : Additive North.GQ →+ Fin (nS))
    (β : (ι → Fin (nS)) → Additive North.GQ →+ Fin (nS)) : Prop :=
  (∀ e, tupleSel E p a (β e) = tupleSel E p a α) ∧ Finite (tupleSel E p a α) ∧
    ∀ m : ℕ, ∀ hm : 0 < m, Matrices E p a K β hm (Module.finrank (ZMod p) (tupleSel E p a α))

include hp good lc M lcψ fixed hquiet odd fs in
theorem joint (h₀ : M.q₀ ∈ quiet) : Joint E p a K (α₀) (β₀) := by
  refine ⟨constant_residual E p a hp good K χ lc M quiet odd hquiet ψ lcψ fixed,
    finite_residual E p a hp good K χ lc M quiet odd hquiet (Set.toFinite s),?_⟩
  intro m hm
  rw [← (residualEquiv E p a hp good K χ lc M quiet odd hquiet).finrank_eq]
  exact matrices E p a hp good K χ lc M quiet ψ lcψ fixed hm hquiet odd h₀

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.distinct
#print axioms ECPoints.Global.NorthBridge.Higher.joint
