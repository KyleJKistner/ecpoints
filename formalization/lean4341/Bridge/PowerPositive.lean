import Bridge.PowerActual

/-!
# Fixed primitive local conditions

At active places the integral and residual charts are derived from one
point tower. At the other retained places both positive terms vanish.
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

noncomputable abbrev chartResidual (v : s) :
    Positive ((Frame.action (A₀) (C).ρ).comp ((B₀).loc v)) (𝓝) :=
  letI := M₀
  (PowerLocal.chartDecomposition (A := B₀) (O := fun _ => 𝓝) (C) (A₀) (D) (u) (ρ₀) v ((X₀) v.val)).positive
    (Tower.Place.localLevel (atResidue (C) (A₀)) ((B₀).loc v))

variable {ι : Type} [Fintype ι]

noncomputable abbrev chartBase (m : ℕ) (ν₀ : GKS (supQ s) →* Switches ι (nS)) (v : s) :
    Positive ((specialized (reduce (A₀) ((C).fJ m)) ν₀ 1).comp ((B₀).loc v)) (𝓝) :=
  letI := M₀
  (PowerLocal.chartDecomposition (A := B₀) (O := fun _ => 𝓝) (C) (A₀) (D) (u) (ρ₀) v ((X₀) v.val)).positive
    (Tower.Place.localLevel (atLevel (C) (A₀) ν₀ m) ((B₀).loc v))

variable (quiet : Set s)
local notation "R₀" => chartResidual E p a hp good K χ lc M
local notation "F₀" => chartBase E p a hp good K χ lc M

noncomputable def diagram :
    Diagram (B₀) (Frame.action (A₀) (C).ρ) (𝓝) (fun _ => 𝓝) where
  mul := mul_nhds
  local_mul _ := mul_nhds
  loc v _ := (Prime.continuous_loc point s v.val).continuousAt
  act := residual_lc E p a hp good K χ lc
  pos v := if v ∈ quiet then Positive.silent _ _ else (R₀) v

local notation "G₀" => diagram E p a hp good K χ lc M quiet

theorem quiet_residual (v : s) (hv : v ∈ quiet) :
    (G₀).pos v = Positive.silent _ _ := ite_eq_left hv

theorem active_residual (v : s) (hv : v ∉ quiet) :
    (G₀).pos v = (R₀) v := ite_eq_right hv

theorem silent (h : M.q₀ ∈ quiet) : ((G₀).pos M.q₀).u0 = ⊥ := by
  rw [quiet_residual E p a hp good K χ lc M quiet M.q₀ h]
  rfl

variable (m : ℕ) (ψ : ι → Additive (GKS (supQ s)) →+ Fin (p.val^(a+1)))
  (lcψ : ∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g)))
  (fixed : ∀ v ∉ quiet, ∀ g, ν ψ ((Prime.sites NorthBridge.point M).loc v g) = 1)

noncomputable def fixedDiagram :
    FixedDiagram (B₀) (𝓝) (fun _ => 𝓝) (reduce (A₀) ((C).fJ m)) (ν ψ) where
  base := {
    mul := mul_nhds
    local_mul _ := mul_nhds
    loc v _ := (Prime.continuous_loc point s v.val).continuousAt
    act := Signed.reduced_action_lc ((C).fJ m) (reduce_lc E p a hp good K χ lc m)
    pos v := if v ∈ quiet then Positive.silent _ _ else (F₀) m (ν ψ) v }
  continuous := reduce_lc E p a hp good K χ lc m
  switches := Signed.switch_lc ψ lcψ
  silent v h := ite_eq_left (show v ∈ quiet from by_contra fun hv => h (fixed v hv))

local notation "Q₀" => fixedDiagram E p a hp good K χ lc M quiet m ψ lcψ fixed

theorem quiet_base (v : s) (hv : v ∈ quiet) :
    (Q₀).base.pos v = Positive.silent _ _ := ite_eq_left hv

theorem active_base (v : s) (hv : v ∉ quiet) :
    (Q₀).base.pos v = (F₀) m (ν ψ) v := ite_eq_right hv

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.chartBase
#print axioms ECPoints.Global.NorthBridge.Higher.chartResidual
#print axioms ECPoints.Global.NorthBridge.Higher.diagram
#print axioms ECPoints.Global.NorthBridge.Higher.fixedDiagram
#print axioms ECPoints.Global.NorthBridge.Higher.silent
