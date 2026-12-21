import Bridge.ProcyclicPowerInduced
import Bridge.ProcyclicPowerDual
import Bridge.ProcyclicPowerResidues
import Bridge.Statement

/-!
# A witness for every twist data quantifier in the joint Haar statement

The module structure is characterized by the inverse geometric rotation.
This construction does not assert that arbitrary data have this property.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7800
set_option synthInstance.maxHeartbeats 300000
namespace ECPoints.Global.RelativeVariety
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Curve Residues

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (χ : GQ →* Multiplicative (ZMod (p.val ^ (k + 1)))) (hc : IsLocallyConstant χ)
  (odd : 3 ≤ p.val)

local notation "D" => modelAll E p k (decode p k χ) (decode_lc p k χ hc)
local notation "K" => Coef.standard p.val k

def data : CyclotomicTwistData E p k χ where
  abVar := (D).variety
  dualMod := (D).dualModule (K) odd
  geomEquiv := geom (D) (twistGeomSubgroup E p k) (fun _ => Iff.rfl)
  geomEquiv_gal := geom_decoded χ (D) (twistGeomSubgroup E p k) (fun _ => Iff.rfl)

theorem action (f : (D).variety.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)
    (x : (D).variety.SelInf ℚ p.val) :
    letI : Module (K).A ((D).variety.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) :=
      (data E p k χ hc odd).dualMod
    ((K).C.u • f) x = f ((D).rotation.symm x) :=
  (D).dual_root (K) odd f x

variable {G : Type} [CommGroup G] [Fintype G]

theorem marked_lc (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))) (φ : MarkedExt G) :
    IsLocallyConstant (ℓ.comp φ.1) := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  exact ((IsLocallyConstant.iff_continuous φ.1).mpr φ.2.1).comp ℓ

def family (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))) (φ : MarkedExt G) :
    CyclotomicTwistData E p k (ℓ.comp φ.1) :=
  data E p k _ (marked_lc p k ℓ φ) odd

end ECPoints.Global.RelativeVariety

#print axioms ECPoints.Global.RelativeVariety.action
#print axioms ECPoints.Global.RelativeVariety.family
