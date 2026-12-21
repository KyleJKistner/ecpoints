import Bridge.PowerSites
import Bridge.PowerResidual
import Bridge.NorthCriterion
import Bridge.NorthVanishing

/-!
# Arithmetic interpretation of the residual diagram

Each retained test is the principal test for the diagonal copy of
E[p]. The rank-zero sites admit every closed cochain.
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


open ECPoints.Curve ECPoints.Local.Points ECPoints.PadicChart
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open ResidualRows KummerControl
open scoped ECPoints.Tate
local notation "L" => Frame.action (A₀) K.C.ρ
local notation "ξ" => localChar p a χ
local notation "V" => RelativeTwist.kernel (pow_succ p.val a)

theorem chart_criterion (v : s)
    (z : FibreSubgroup.cycles ((L).comp ((B₀).loc v)) (𝓝)) :
    z.val ∈ localImage ((R₀) v) ↔
      Principal (RelativeTwist.action (V) (Curve.localAction E v.val) ((ξ) v.val))
        (diagonal E p a v.val ∘ z.val) := by
  let := M₀
  let c := (D).frameAt_compatible (u) (A₀) (ρ₀)
  let Q := atResidue (C) (A₀)
  let X := (Tower.torsionSequence c Q).restrict ((B₀).loc v)
  let P₀ := ((X₀) v.val).points (D) (u) (A₀) (ρ₀)
  let := ((X₀) v.val).finite (D) (u) (A₀) (ρ₀)
  let C₀ := PowerLocal.chartDecomposition (A := B₀) (O := fun _ => 𝓝)
    (C) (A₀) (D) (u) (ρ₀) v ((X₀) v.val)
  exact positive_criterion C₀ (Tower.Place.localLevel Q ((B₀).loc v)) X
    (P₀.v.identify c Q) (diagonal E p a v.val)
    (chart_first E p a hp good K χ lc v.val) z

theorem chart_test (v : s) (z : placeCycles ((L).comp ((B₀).loc v)) (𝓝)) :
    z.val ∈ localImage ((R₀) v) ↔ z.val ∈ precycles (localTest E p a χ v.val) := by
  have hv : (L).comp ((B₀).loc v) = localRep E p v.val :=
    local_rep E p a hp good K χ v.val
  have hz : z.val ∈ placeCycles (localRep E p v.val) (𝓝) := by
    rw [← hv]
    exact z.property
  let y : placeCycles (localRep E p v.val) (𝓝) := ⟨z.val,hz⟩
  refine (chart_criterion E p a hp good K χ lc M v z).trans ?_
  change _ ↔ y.val ∈ precycles (space E p a v.val ((ξ) v.val))
  rw [mem_precycles,space_mk]

theorem realizes (odd : 2 < p.val) (hquiet : ∀ v ∈ quiet, Quiet E p v.val) (v : s) :
    realizesAt E p M (localTest E p a χ) (G₀) v := by
  intro z
  by_cases hv : v ∈ quiet
  · have h : Subsingleton (PlaceH1 ((L).comp ((B₀).loc v)) (𝓝)) := by
      rw [show (L).comp ((B₀).loc v) = localRep E p v.val from
        local_rep E p a hp good K χ v.val]
      exact quiet_classes E p odd (hquiet v hv)
    have ha (pos : Positive ((L).comp ((B₀).loc v)) (𝓝)) :
        z.val ∈ localImage pos := by
      apply (Transport.positive_iff pos z).mpr
      rw [Subsingleton.elim ((placeBoundaries _ _).mkQ z) 0]
      exact Submodule.zero_mem _
    exact iff_of_true (ha _) ((chart_test E p a hp good K χ lc M v z).mp (ha _))
  rw [active_residual E p a hp good K χ lc M quiet v hv]
  exact chart_test E p a hp good K χ lc M v z

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.chart_test
#print axioms ECPoints.Global.NorthBridge.Higher.realizes
