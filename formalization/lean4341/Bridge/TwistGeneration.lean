import Bridge.SAVGeneration
import Bridge.IrreducibleAssembly

/-!
# The finite generation hypothesis in the joint Haar reduction
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8200

namespace ECPoints.Conductor
open ECPoints.Statement
variable {G : Type} [CommGroup G] [Fintype G]

theorem twist_finite (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) :
    ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
      (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1)) (φ : MarkedExt G),
      let tw := twist φ
      letI := tw.dualMod
      Module.Finite (CycloRing p k) (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) := by
  intro k ℓ twist φ
  let tw := twist φ
  let := tw.dualMod
  exact Global.Characters.finite_sav tw.abVar ℚ p.val k (Coef.standard p.val k)

end ECPoints.Conductor

#print axioms ECPoints.Conductor.twist_finite
