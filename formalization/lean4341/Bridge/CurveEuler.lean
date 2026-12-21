import Bridge.EulerTail

/-!
# Local Euler formula away from p for rational elliptic curves

The degree-one and degree-two groups in this identity are the continuous
cohomology spaces in the archive. The local representation can be reducible.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000

namespace ECPoints.Curve
open Selmer Primitive ContinuousFibre Module
open ECPoints.Local
open OAI.NumberTheory.Transcendence Arith.LocalCoh Modularity.Def.LocalEP
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open scoped Topology ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
local notation "k" => ZMod p

abbrev localSecond := Tail.second (scalar_conditions p q).mul (local_lc E p q)

theorem finite_second : Finite (localSecond E p q) := by
  have := Top.finiteH (atPrime p q)
    ((IsLocallyConstant.iff_eventually_eq _).mpr (local_lc E p q))
  exact Finite.of_injective _
    (Tail.comparison (scalar_conditions p q).mul (local_lc E p q)).injective

theorem local_ker : (localRep E p q).ker ≤ (atPrime p q).T.ker := by
  intro g hg
  have e : residual E p (loc q g) = 1 := MonoidHom.mem_ker.mp hg
  have h : ((atPrime p q).w g).val = 1 := by
    rw [← scalar_at]
    change (cycl₁ p (loc q g) : k) = 1
    rw [← residual_det E p,e,map_one]
  rw [MonoidHom.mem_ker]
  refine LinearMap.ext fun x => ?_
  change ((atPrime p q).w g).val * x = x
  rw [h,one_mul]

theorem local_defect (hp : 3 ≤ p.val) (ne : p ≠ q) :
    D (atPrime p q).deg (localRep E p q) = 0 :=
  Euler.plane_zero (atPrime p q) (fun eq => ne (Subtype.ext eq)) (Frames.two_ne hp)
    ((IsLocallyConstant.iff_eventually_eq _).mpr (local_lc E p q))
    (localFrame E p q (realCoordinates E p hp)) (local_ker E p q)

theorem local_formula (b : Coordinates p) (zero : D (atPrime p q).deg (localRep E p q) = 0) :
    finrank k (classesAt E p q) =
      2 * (finrank k (localSecond E p q) + (atPrime p q).deg) := by
  have sim (g : GLoc q) (x y : Leaf p) :
      duality p b (localRep E p q g x) (localRep E p q g y) =
        (atPrime p q).T g (duality p b x y) := by
    refine (volume_sim E p q b g x y).trans ?_
    rw [scalar_at]
    rfl
  have dim : finrank k (Leaf p) = 2 := by rw [b.finrank_eq,finrank_prod,Module.finrank_self]
  have e := (Tail.comparison (scalar_conditions p q).mul (local_lc E p q)).finrank_eq
  rw [show finrank k (localSecond E p q) = _ from e]
  exact Euler.rank (atPrime p q) (duality p b) sim
    ((IsLocallyConstant.iff_eventually_eq _).mpr (local_lc E p q)) dim zero

theorem euler_away (hp : 3 ≤ p.val) (ne : p ≠ q) :
    finrank k (classesAt E p q) = 2 * finrank k (localSecond E p q) := by
  have hn : p.val ≠ q.val := fun e => ne (Subtype.ext e)
  simpa [FieldBase.deg,hn] using
    local_formula E p q (realCoordinates E p hp) (local_defect E p q hp ne)

end ECPoints.Curve

#print axioms ECPoints.Curve.finite_second
#print axioms ECPoints.Curve.local_ker
#print axioms ECPoints.Curve.local_defect
#print axioms ECPoints.Curve.euler_away
