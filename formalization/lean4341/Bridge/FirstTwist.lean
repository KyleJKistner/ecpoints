import Bridge.ResidualTwist
import Bridge.FirstPresentation

/-!
# The order-p presentation in the joint Haar notation
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8000

namespace ECPoints.Global.NorthBridge.First
open OAI.NumberTheory.RankCircuits.XL North Reef
open Statement Selmer.Primitive Selmer.SwitchRing.Frame.Arithmetic
open Filter Additive CyclotomicVariety Signed
open scoped Classical Topology ECPoints.Tate Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (α : Additive GQ →+ Fin p.val) (lc : LC₁ (𝓝) (fun g => α (ofMul g))) (odd : 3 ≤ p.val)
local notation "D" => CyclotomicVariety.model E p α lc
local notation "K" => Coef.first p.val

def data : CyclotomicTwistData E p 0 (PrimeSwitch.level p α) where
  abVar := (D).variety
  dualMod := (D).dualModule (K).C odd
  geomEquiv := geom (D) (twistGeomSubgroup E p 0) (fun _ => Iff.rfl)
  geomEquiv_gal := geom_action (D) (twistGeomSubgroup E p 0) (fun _ => Iff.rfl)

local notation "d" => Module.finrank (ZMod p) (tupleSel E p α)

theorem presentation (hi : (Curve.residual E p).IsIrreducible) :
    let tw := data E p α lc odd
    letI := tw.dualMod
    residualDim p 0 (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) = d ∧
      ∃ Y : SkewHerm p 0 d, Nonempty (skewCoker Y ≃ₗ[CycloRing p 0]
        (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)) := by
  let : Module (CycloRing p 0) ((D).variety.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) :=
    (D).dualModule (K).C odd
  obtain ⟨Y,sk,red,h⟩ := presented E p α lc odd hi
  let U : SkewHerm p 0 d := ⟨Y,red,sk⟩
  obtain ⟨e⟩ := h (D)
  exact ⟨Conductor.residual_presentation p 0 d U (M := ((D).variety.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)) e,U,⟨e⟩⟩

end ECPoints.Global.NorthBridge.First

#print axioms ECPoints.Global.NorthBridge.First.data
#print axioms ECPoints.Global.NorthBridge.First.presentation
