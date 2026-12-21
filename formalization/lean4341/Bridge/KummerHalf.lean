import Bridge.KummerCondition
import Bridge.LocalPointIndex
import Bridge.UnramifiedCurve

/-!
# Half dimension of the Kummer image at every finite prime

The geometric point-index computation supplies the missing index.
The Kummer dimension formula holds also at 2. Half dimension of the
ambient H¹ uses the Euler calculation for odd coefficient prime.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
namespace ECPoints.Curve
open OAI.NumberTheory.RankCircuits.XL.Reef
open Selmer Module ArithDual.Audit
open scoped ECPoints.Tate
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
local notation "k" => ZMod p

theorem point_index : PointIndex E p q :=
  PadicChart.point_index p q (spread E ℚ_[q])

theorem kummer_rank :
    finrank k (kummerSpace E p q) =
      finrank k (Representation.invariants (localRep E p q)) + if q = p then 1 else 0 :=
  (index_iff E p q).mp (point_index E p q)

theorem kummer_half (hp : 3 ≤ p.val) :
    finrank k (classesAt E p q) = 2 * finrank k (kummerSpace E p q) :=
  (kummer_half_iff E p q hp).mpr (point_index E p q)

theorem kummer_positive_rank (hp : 3 ≤ p.val) :
    finrank k (Pos (kummerCondition E p q)) =
      finrank k (localSecond E p q) + if q = p then 1 else 0 :=
  kummer_dim E p q hp (point_index E p q)

theorem kummer_unramified_ranks :
    finrank k (kummerSpace E p q) =
      finrank k (unramifiedAt E p q) + if q = p then 1 else 0 := by
  rw [kummer_rank,unramified_fixed]

end ECPoints.Curve

#print axioms ECPoints.Curve.point_index
#print axioms ECPoints.Curve.kummer_rank
#print axioms ECPoints.Curve.kummer_half
#print axioms ECPoints.Curve.kummer_positive_rank
#print axioms ECPoints.Curve.kummer_unramified_ranks
