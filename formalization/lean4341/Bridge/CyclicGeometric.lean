import Bridge.CharacterExponent
import Bridge.CyclicPrimitive
import Bridge.ProcyclicPowerInduced
import Bridge.ProcyclicPowerResidues
import Bridge.ProcyclicPowerDual

/-!
# The geometric twist criterion on the original marked extension

No new scalar compatibility assumption is needed to pass from a
uniformizer annihilator on the dual to an additive exponent bound.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7800
set_option synthInstance.maxHeartbeats 310000

namespace ECPoints.CyclicRank
open OAI.NumberTheory.RankCircuits.XL North
open Global Global.RelativeVariety Global.RelativeVariety.Residues
open Function Filter Topology
open scoped Fin.CommRing Classical

variable {G : Type} [CommGroup G] (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (p : Nat.Primes) (k : ℕ)
  (φ : GQ →* G) (ℓ : G →* Multiplicative (Layer p k))

def projection : G →* Multiplicative (ZMod (p.val ^ (k+1))) :=
  (AddEquiv.toMultiplicative (coord p k).toAddEquiv).toMonoidHom.comp ℓ

theorem projection_onto (hℓ : Surjective ℓ) : Surjective (projection p k ℓ) :=
  (AddEquiv.toMultiplicative (coord p k).toAddEquiv).surjective.comp hℓ

theorem decode_projection :
    decode p k ((projection p k ℓ).comp φ) = character φ ℓ := by
  exact decode_encode p k (character φ ℓ)

variable (D : RelativeVariety.Model E p k (decode p k ((projection p k ℓ).comp φ)))
  (K : Coef.Model p.val (p.val ^ (k+1))) (odd : 3 ≤ p.val)

include odd in
theorem primitive_of_geometric
    [Module K.A (D.variety.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)]
    {r : ℕ} (h : ∀ f : D.variety.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val,
      K.C.π ^ r • f = 0) : PrimitiveTest E p φ k ℓ := by
  have kill := Characters.detected_bound p.val (D.variety.torsion_selInf ℚ p.val) K h
  unfold PrimitiveTest
  rw [← decode_projection p k φ ℓ]
  apply test_of_bound _ E p (pow_pos p.property.pos r)
  intro x
  obtain ⟨y,rfl⟩ := (D.selmerEquiv odd).surjective x
  rw [← map_nsmul,kill y,map_zero]

end ECPoints.CyclicRank

#print axioms ECPoints.CyclicRank.primitive_of_geometric
