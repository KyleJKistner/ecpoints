import Bridge.PowerEvery
import Bridge.TwistModel
import Bridge.ResidualTwist

/-!
# All-order presentations and residual dimensions for the marked sample

The entire affine family of quiet variations comes from one integral
group-ring matrix. It suffices that the projected characters admit this
form. No distributional assumption on the matrix is used.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 8900

namespace ECPoints.Conductor.Primitive
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Curve
open ECPoints.Global ECPoints.Global.RelativeVariety Residues
open ECPoints.Global.NorthBridge
open Selmer Selmer.Primitive Selmer.KummerPreimage Selmer.Normalize
open Selmer.SwitchRing Selmer.SwitchRing.Frame Matrix
open Selmer.SwitchRing.Frame.Arithmetic (total total_apply)
open Filter Function Topology ECPoints.PrimePowerSwitch
open scoped Classical Fin.CommRing ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)

local notation "K" => Coef.standard p.val k
local notation "N" => p.val^(k+1)
local notation "R₀" => CycloRing p k

def Realizes (χ : GQ →* Multiplicative (ZMod (N))) (hc : IsLocallyConstant χ)
    {d : ℕ} (Y : SkewHerm p k d) : Prop :=
  let tw := data E p k χ hc odd
  letI := tw.dualMod
  SameIsoClass (R := (R₀)) (skewCoker Y)
    (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)

variable (ξ : Additive GQ →+ Fin (p.val^(k+1)))
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (θ : ι → Additive GQ →+ Fin (p.val^(k+1)))

def size : ℕ := Module.finrank (ZMod p) (Higher.tupleSel E p k ξ)

local notation "d₀" => size E p k ξ
local notation "Γ" => Switches ι (N)

include hi in
theorem simultaneous
    (hc : LC₁ (𝓝) (fun g => ξ (.ofMul g))) (ht : ∀ i, LC₁ (𝓝) (fun g => θ i (.ofMul g)))
    (away : ∀ q, ¬ Quiet E p q → ∀ i j, θ i (.ofMul (North.loc q j)) = 0) :
    ∃ Δ : Matrix (Fin (d₀)) (Fin (d₀)) (GroupRing (R₀) (Γ)), Δᴴ = -Δ ∧
      Δ.map (Selmer.SwitchRing.residue (Γ) (K).C.ρ) = 0 ∧
      ∀ e : ι → Fin (N), ∃ Y : SkewHerm p k (d₀),
        Y.1 = Δ.map (specialize (K).C.root e) ∧
        ∀ (χ : GQ →* Multiplicative (ZMod (N))) (lc : IsLocallyConstant χ),
          total ξ θ e = decode p k χ → Realizes E p k odd χ lc Y := by
  obtain ⟨_,Δ,sk,red,all⟩ := Higher.every E p k (K) odd ξ θ hi hc ht away
  refine ⟨Δ,sk,red,fun e => ?_⟩
  obtain ⟨u,v,_,he⟩ := all e
  refine ⟨⟨_,v,u⟩,rfl,?_⟩
  intro χ lc h
  rw [h] at he
  exact he (modelAll E p k (decode p k χ) (decode_lc p k χ lc))

end ECPoints.Conductor.Primitive
#print axioms ECPoints.Conductor.Primitive.simultaneous
