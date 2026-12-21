import Bridge.HaarFiniteApproxPresent

/-!
# Retain the normalized finite source at each precision

The geometric family supplies a trace input and a fixed-basis realization.
Keep this evidence when converting the finite cokernel to the actual
relative Selmer presentation. It is needed by the one-pair calculation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 9300

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global.NorthBridge ECPoints.Global.NorthBridge.Higher
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame
open Selmer.SwitchRing.Frame.Arithmetic (ν)
open Function Topology ECPoints.PrimePowerSwitch
open Filter Boundary ContinuousFibre Normalize
open OAI.NumberTheory.RankCircuits.XL
open Selmer.Duality Selmer.ResidualRows
open ECPoints.RelativeTwist (kernel)
open scoped Classical ECPoints.Tate

/-- Retain the realization component of the dependent geometric result.
The argument fixes the precise trace-input type and residual basis. -/
def realizationOf {D X : Sort*} {F G : D → X → Prop}
    (_ : ∃ data : D, ∃ x : X, F data x ∧ G data x) (x : X) : Prop :=
  ∃ data, F data x

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  {s : Set Nat.Primes} (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  (χ : Additive (GKS (supQ s)) →+ Fin (p.val ^ (k + 1)))
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))
  (M : Prime.Marks s) (quiet : Set s)
  {I : Type} [Fintype I] [DecidableEq I]
  (ψ : I → Additive (GKS (supQ s)) →+ Fin (p.val ^ (k + 1)))
  (lcψ : ∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g)))
  (fixed : ∀ v ∉ quiet, ∀ g, ν ψ ((Prime.sites NorthBridge.point M).loc v g) = 1)
  (hquiet : ∀ v ∈ quiet, Quiet E p v.val)
  (odd : 2 < p.val) [Fintype s] (h₀ : M.q₀ ∈ quiet)

local notation "K" => Coef.standard p.val k
local notation "N" => p.val ^ (k + 1)
local notation "B₀" => kernel (pow_succ p.val k)
local notation "G₀" => diagram E p k hp good (K) χ lc M quiet
local notation "d₀" => Module.finrank (ZMod p) (GlobalSelmer (G₀))
local notation "β" => pulled p k χ ψ

theorem levelBound (p : Nat.Primes) (k m : ℕ) :
    m ≤ (p.val ^ (k + 1)).totient * (m + 1) :=
  (Nat.le_succ m).trans (Nat.le_mul_of_pos_left _
    (Nat.totient_pos.mpr (pow_pos p.property.pos _)))

def HasRealization (n : ℕ) (A : FiniteSwitchMatrix p k (d₀) (n + 1) I) : Prop :=
  letI := tupleOrder (K).C (tateData E p hp good)
    (rfl : (N) = p.val ^ (k + 1)) (K).primitive (unramifiedPoints E s)
  realizationOf (Higher.family E p k hp good (K) χ lc M quiet ψ lcψ fixed
    (Nat.succ_pos n) hquiet odd (n + 1) (levelBound p k (n + 1)) h₀).2 A

theorem realized_at_level (n : ℕ) :
    ∃ A : FiniteSwitchMatrix p k (d₀) (n + 1) I,
      HasRealization E p k hp good χ lc M quiet ψ lcψ fixed hquiet odd h₀ n A ∧
      FinitePresent E (β) n A := by
  let := tupleOrder (K).C (tateData E p hp good)
    (rfl : (N) = p.val ^ (k + 1)) (K).primitive (unramifiedPoints E s)
  obtain ⟨_, data₁, W, src, sk, red, all⟩ := Higher.family E p k hp good (K) χ lc M quiet
    ψ lcψ fixed (Nat.succ_pos n) hquiet odd (n + 1) (levelBound p k (n + 1)) h₀
  refine ⟨W, ⟨data₁, src⟩, sk, red, fun e => ?_⟩
  obtain ⟨_, _, _, ⟨iso⟩⟩ := all e
  let Y := W.map (specialize ((K).C.reduced_root (n + 1)) e)
  let Z := RelativeTwist.sel (B₀) E p ((β) e)
  let := RelativeTwist.selModule E p k ((β) e) (K)
  let := Characters.contragredient p.val (K).A Z
  let _ : Module (K).A (Coker Y) := Module.compHom (Coker Y) ((K).C.fJ (n + 1))
  have mid := Higher.dualEquiv E p k hp good (K) χ lc M quiet ψ lcψ fixed
    (Nat.succ_pos n) hquiet e odd (Pruefer p.val) ((K).C.π ^ (n + 1))
  exact ⟨(iso.trans mid).trans (Characters.finiteDualEquiv p.val (K).A Z ((K).C.π ^ (n + 1)))⟩

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.realized_at_level
