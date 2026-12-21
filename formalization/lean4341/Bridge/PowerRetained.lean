import Bridge.PowerSilence
import Bridge.PowerAt

/-!
# Infinite geometry at retained sites

The positive part used for the determinant family equals the true
principal condition at each active place. At other retained places
the class space vanishes, even with a nontrivial local switch.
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
  {m : ℕ} (hm : 0 < m)
local notation "Q₀" => fixedDiagram E p a hp good K χ lc M quiet m ψ lcψ fixed

variable (hquiet : ∀ v ∈ quiet, Quiet E p v.val)
  (e : ι → Fin (p.val^(a+1)))

local notation "Y" => computedSites E p a hp good K χ lc M quiet ψ lcψ fixed hm hquiet
    (fun v _ => pair_at E p a hp good K χ lc (Subtype.val v) m hm)

open OAI.NumberTheory.RankCircuits.XL
open ECPoints.RelativeTwist (kernel Tuples translate toTuple primitiveEquiv)
open Tower FibreSubgroup
open scoped Fin.CommRing ECPoints.Tate
local notation "c₀" => signedCompatible E p a hp good K χ lc
local notation "V₀" => signedGroup E p a hp good K χ lc
local notation "A₁" => atLevel (C) (A₀) (ν ψ) m
local notation "A₂" => atResidue (C) (A₀)
local notation "Δ" => geometricLayers (c₀) (A₁) (A₂)
local notation "π₀" => digits_surjective (C) (TateData.prime D₀) (N₀) (TateData.size D₀)
local notation "H₀" => switched E p a hp good K χ lc ψ e m

abbrev siteBaseline : Baseline (Q₀) (Δ) := by
  letI := M₀
  exact GeometricPlaces.baseline (red := transition (C) hm (A₀) (ν ψ) (d₀) (π₀))
    (c₀) (A₁) (A₂) (WeilTower.Family.places (Y)) (WeilTower.Family.charts (Y))

local notation "B" => siteBaseline E p a hp good K χ lc M quiet ψ lcψ fixed hm hquiet

variable (v : s)
local notation "j" => Prime.loc NorthBridge.point s v.val
local notation "ξ" => localChar p a (total χ ψ e) v.val
local notation "U" => RelativeTwist.action (kernel (pow_succ p.val a)) (Curve.localAction E v.val) (ξ)
local notation "ι₀" => localization E p a v.val s

theorem active_mem (hv : v ∉ quiet)
    (z : cycles ((primaryAction (c₀)).comp (j)) (𝓝)) :
    (boundaries _ _).mkQ z ∈ (B).retained v (fixed v hv) ↔
      Principal (U) (fun g => (ι₀) (z.val g).val) := by
  let := M₀
  let X := ((X₀) v.val).points (D) (u) (A₀) (ρ₀)
  let P₁ := X.data (c₀) ((C).digits (π₀))
  have eq : (B).retained v (fixed v hv) = P₁.infinite := by
    change ((Y) v).retained = P₁.infinite
    unfold computedSites
    simp only [dite_eq_right hv]
    rfl
  rw [eq,fixed_char p a χ ψ e v.val (fixed v hv)]
  exact P₁.mem_infinite z

theorem retained_mem (odd : 2 < p.val)
    (z : cycles ((H₀).comp (j)) (𝓝)) :
    (boundaries _ _).mkQ z ∈ (B).places (character (C).root e) v ↔
      Principal (U) (fun g => (ι₀) (z.val g).val) := by
  by_cases hv : v ∈ quiet
  · exact quiet_principal E p a hp good K χ lc ψ e m v.val
      lcψ odd (hquiet v hv) _ z
  · exact TowerTests.fixed_test (B) (character (C).root e) v (fixed v hv)
      (fun y => Principal (U) (fun g => (ι₀) (y g).val))
      (active_mem E p a hp good K χ lc M quiet ψ lcψ fixed hm hquiet e v hv) z

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.siteBaseline
#print axioms ECPoints.Global.NorthBridge.Higher.retained_mem
