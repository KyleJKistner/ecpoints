import Bridge.CurveEuler
import Bridge.EulerHere

/-!
# Local Euler formula for the residual representation of a rational elliptic curve

For p odd and any finite prime q, the dimension of H¹ is twice the
dimension of H², with two extra dimensions precisely when q = p.
Both groups are the continuous cohomology spaces from the Selmer library.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace ECPoints.Curve
open Selmer Primitive ContinuousFibre ResidualRows Module
open ECPoints.Local
open OAI.NumberTheory.Transcendence Arith.LocalCoh Modularity.Def Modularity.Def.LocalEP
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open scoped Topology ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
local notation "k" => ZMod p

theorem defect_at_p (hp : 3 ≤ p.val) : D (atPrime p p).deg (localRep E p p) = 0 := by
  have d : finrank k (Leaf p) = 2 := by
    rw [(realCoordinates E p hp).finrank_eq,finrank_prod,Module.finrank_self]
  exact Classes.plane (p.property.odd_of_ne_two (by omega))
    ((IsLocallyConstant.iff_eventually_eq _).mpr (local_lc E p p)) d

theorem euler_at_p (hp : 3 ≤ p.val) :
    finrank k (classesAt E p p) = 2 * (finrank k (localSecond E p p) + 1) := by
  have e : (atPrime p p).deg = 1 := Classes.deg_self p
  simpa only [e] using local_formula E p p (realCoordinates E p hp) (defect_at_p E p hp)

theorem euler_at (hp : 3 ≤ p.val) :
    finrank k (classesAt E p q) =
    2 * (finrank k (localSecond E p q) + if q = p then 1 else 0) := by
  by_cases h : q = p
  · subst q
    simpa using euler_at_p E p hp
  · simpa [h] using euler_away E p q hp (Ne.symm h)

theorem euler_fixed (hp : 3 ≤ p.val) :
    finrank k (classesAt E p q) =
    2 * (finrank k (Representation.invariants (localRep E p q)) + if q = p then 1 else 0) := by
  let b := realCoordinates E p hp
  have sim (g : GLoc q) (x y : Leaf p) :
      duality p b (localRep E p q g x) (localRep E p q g y) =
        (atPrime p q).T g (duality p b x y) := by
    refine (volume_sim E p q b g x y).trans ?_
    rw [scalar_at]
    rfl
  have lc := (IsLocallyConstant.iff_eventually_eq _).mpr (local_lc E p q)
  have fixed : LinearMap.ker (Euler.boundary lc) = (Representation.invariants (localRep E p q)) :=
    Submodule.ext fun x => (Euler.ker_boundary lc x).trans (Representation.mem_invariants _ _).symm
  have e := (Euler.fixedEquiv (atPrime p q) (duality p b) sim lc).finrank_eq
  rw [fixed,← Top.top_dim (atPrime p q) SESUpgrade.assemblyStep lc] at e
  have c := (Tail.comparison (scalar_conditions p q).mul (local_lc E p q)).finrank_eq
  rw [euler_at E p q hp,show finrank k (localSecond E p q) = _ from c,e]

end ECPoints.Curve

#print axioms ECPoints.Curve.defect_at_p
#print axioms ECPoints.Curve.euler_at_p
#print axioms ECPoints.Curve.euler_at
#print axioms ECPoints.Curve.euler_fixed
