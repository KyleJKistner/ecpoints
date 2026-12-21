import Bridge.ProcyclicAction
import Selmer.GeoRankPlace

/-!
# Fixed signed local conditions

An active prime uses the same integral decomposition for the baseline
and residual positive terms. Quiet primes use the zero complex in both.
The switch vanishing condition is needed only at active primes.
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

noncomputable abbrev chartResidual (v : s) :
    Positive ((Frame.action (A₀) C.ρ).comp ((B₀).loc v)) (𝓝) :=
  letI := tupleModule C (D₀).prime (P)
  (chartDecomposition (A := B₀) (O := fun _ => 𝓝) C (A₀) (D) (u) (ρ₀) v ((X₀) v.val)).positive
    (Tower.Place.localLevel (atResidue C (A₀)) ((B₀).loc v))

variable {ι : Type} [Fintype ι]

noncomputable abbrev chartBase (m : ℕ) (ν₀ : GKS (supQ s) →* Switches ι p.val) (v : s) :
    Positive ((specialized (reduce (A₀) (C.fJ m)) ν₀ 1).comp ((B₀).loc v)) (𝓝) :=
  letI := tupleModule C (D₀).prime (P)
  (chartDecomposition (A := B₀) (O := fun _ => 𝓝) C (A₀) (D) (u) (ρ₀) v ((X₀) v.val)).positive
    (Tower.Place.localLevel (atLevel C (A₀) ν₀ m) ((B₀).loc v))

variable (quiet : Set s)
local notation "R₀" => chartResidual E p hp good C complete χ lc M
local notation "F₀" => chartBase E p hp good C complete χ lc M

noncomputable def diagram :
    Diagram (B₀) (Frame.action (A₀) C.ρ) (𝓝) (fun _ => 𝓝) where
  mul := mul_nhds
  local_mul _ := mul_nhds
  loc v _ := (Prime.continuous_loc point s v.val).continuousAt
  act := residual_lc E p hp good C complete χ lc
  pos v := if v ∈ quiet then Positive.silent _ _ else (R₀) v

local notation "G₀" => diagram E p hp good C complete χ lc M quiet

theorem quiet_residual (v : s) (hv : v ∈ quiet) :
    (G₀).pos v = Positive.silent _ _ := ite_eq_left hv

theorem active_residual (v : s) (hv : v ∉ quiet) :
    (G₀).pos v = (R₀) v := ite_eq_right hv

theorem silent (h : M.q₀ ∈ quiet) : ((G₀).pos M.q₀).u0 = ⊥ := by
  rw [quiet_residual E p hp good C complete χ lc M quiet M.q₀ h]
  rfl

variable (m : ℕ) (ψ : ι → Additive (GKS (supQ s)) →+ Fin p.val)
  (lcψ : ∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g)))
  (fixed : ∀ v ∉ quiet, ∀ g, ν ψ ((Prime.sites NorthBridge.point M).loc v g) = 1)

noncomputable def fixedDiagram :
    FixedDiagram (B₀) (𝓝) (fun _ => 𝓝) (reduce (A₀) (C.fJ m)) (ν ψ) where
  base := {
    mul := mul_nhds
    local_mul _ := mul_nhds
    loc v _ := (Prime.continuous_loc point s v.val).continuousAt
    act := reduced_action_lc (C.fJ m) (reduce_lc E p hp good C complete χ lc m)
    pos v := if v ∈ quiet then Positive.silent _ _ else (F₀) m (ν ψ) v }
  continuous := reduce_lc E p hp good C complete χ lc m
  switches := switch_lc ψ lcψ
  silent v h := ite_eq_left (show v ∈ quiet from by_contra fun hv => h (fixed v hv))

local notation "Q₀" => fixedDiagram E p hp good C complete χ lc M quiet m ψ lcψ fixed

theorem quiet_base (v : s) (hv : v ∈ quiet) :
    (Q₀).base.pos v = Positive.silent _ _ := ite_eq_left hv

theorem active_base (v : s) (hv : v ∉ quiet) :
    (Q₀).base.pos v = (F₀) m (ν ψ) v := ite_eq_right hv

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.chartBase
#print axioms ECPoints.Global.NorthBridge.Signed.chartResidual
#print axioms ECPoints.Global.NorthBridge.Signed.diagram
#print axioms ECPoints.Global.NorthBridge.Signed.fixedDiagram
#print axioms ECPoints.Global.NorthBridge.Signed.silent
