import Bridge.ProcyclicPositive
import Bridge.NorthCriterion
import Bridge.NorthTwisted

/-!
# Arithmetic meaning of the computed residual diagram

At an active site use the first-kernel square of the actual local chart.
At a quiet site every closed residual cochain is already principal.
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


open ECPoints.Curve ECPoints.Local.Points ECPoints.PadicChart
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open ResidualRows KummerControl
open scoped ECPoints.Tate
local notation "L" => Frame.action (A₀) C.ρ
local notation "ξ" => localChar p χ
local notation "f" => TateData.coefficient (D₀) C complete

theorem chart_criterion (v : s)
    (z : FibreSubgroup.cycles ((L).comp ((B₀).loc v)) (𝓝)) :
    z.val ∈ localImage ((R₀) v) ↔
      Principal (Twist.localU E p v.val ((ξ) v.val))
        ((Twist.diag E p v.val ((ξ) v.val)).i ∘ z.val) := by
  let := tupleModule C (D₀).prime (P)
  let c := (D).frameAt_compatible (u) (A₀) (ρ₀)
  let Q := atResidue C (A₀)
  let X := (Tower.torsionSequence c Q).restrict ((B₀).loc v)
  let P₀ := ((X₀) v.val).points (D) (u) (A₀) (ρ₀)
  let C₀ := chartDecomposition (A := B₀) (O := fun _ => 𝓝)
    C (A₀) (D) (u) (ρ₀) v ((X₀) v.val)
  exact positive_criterion C₀ (Tower.Place.localLevel Q ((B₀).loc v)) X
    (P₀.v.identify c Q) (Twist.diag E p v.val ((ξ) v.val)).i
    (chart_first E p hp good C complete χ lc v.val) z

theorem chart_test (v : s) (z : placeCycles ((L).comp ((B₀).loc v)) (𝓝)) :
    z.val ∈ localImage ((R₀) v) ↔ z.val ∈ precycles (localTest E p χ v.val) := by
  have hv : (L).comp ((B₀).loc v) = localRep E p v.val :=
    signed_at E p hp good C (f) χ v.val
  have hz : z.val ∈ placeCycles (localRep E p v.val) (𝓝) := by
    rw [← hv]
    exact z.property
  let y : placeCycles (localRep E p v.val) (𝓝) := ⟨z.val,hz⟩
  refine (chart_criterion E p hp good C complete χ lc M v z).trans ?_
  change _ ↔ y.val ∈ precycles (Twist.space E p v.val ((ξ) v.val))
  rw [mem_precycles,Twist.mem_space,ECPoints.Local.Unramified.archiveEquiv_mk]
  exact (Wild.mem_kummer (E := Twist.diag E p v.val ((ξ) v.val)) (N := (𝓝)) y).symm

theorem realizes (odd : 2 < p.val) (hquiet : ∀ v ∈ quiet, Quiet E p v.val) (v : s) :
    realizesAt E p M (localTest E p χ) (G₀) v := by
  intro z
  by_cases hv : v ∈ quiet
  · have h := hquiet v hv
    have ha (pos : Positive ((L).comp ((B₀).loc v)) (𝓝)) :=
      quiet_all E p hp good C (f) χ odd h pos z
    exact iff_of_true (ha _) ((chart_test E p hp good C complete χ lc M v z).mp (ha _))
  rw [active_residual E p hp good C complete χ lc M quiet v hv]
  exact chart_test E p hp good C complete χ lc M v z

def residualEquiv (odd : 2 < p.val) (hquiet : ∀ v ∈ quiet, Quiet E p v.val) :
    GlobalSelmer (G₀) ≃ₗ[ZMod p] tupleSel E p (absolute p χ) :=
  twistedEquiv E p hp good χ lc M (G₀) (signed_eq E p hp good C (f) χ)
    (realizes E p hp good C complete χ lc M quiet odd hquiet)

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.chart_test
#print axioms ECPoints.Global.NorthBridge.Signed.residualEquiv
