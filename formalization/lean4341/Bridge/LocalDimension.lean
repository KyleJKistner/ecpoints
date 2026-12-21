import Bridge.BarDimension
import Bridge.AllPlaces

/-!
# Full continuous cohomological dimension at every finite place

The two primes may be equal or distinct. The general formulation also
applies to all open subgroups of the local absolute Galois group.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ECPoints
open OAI.NumberTheory.Transcendence Modularity.Def
open OAI.NumberTheory.RankCircuits.XL North Gal
open Selmer ArithDual
open scoped Topology ECPoints.Tate

namespace Local.FieldBase

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (v : Local.FieldBase p q G)

include v in
theorem rightExact : Global.RightExact (ZMod p) G := by
  intro _ _ _ _ _ _ _ _ _ _ f lc hf
  exact Local.Top.hm_surj v SESUpgrade.assemblyStep lc hf

include v in
theorem cd : CD (ZMod p) (𝓝 : G → Filter G) := by
  have := v.toBase.compact
  exact Global.cd_of_rightExact v.rightExact

end Local.FieldBase

namespace Curve

theorem local_cd (p q : Nat.Primes) : CD (ZMod p) (𝓝 : GLoc q → Filter (GLoc q)) :=
  (atPrime p q).cd

theorem open_cd (p q : Nat.Primes) (U : Subgroup (GLoc q)) (h : IsOpen (U : Set (GLoc q))) :
    CD (ZMod p) (𝓝 : U → Filter U) :=
  ((atPrime p q).sub U h).cd

theorem scalar_vanishing_at (p q : Nat.Primes) :
    ScalarRealization.Compact.Vanishing (localScalar p q) (𝓝) :=
  scalar_CD (scalar_conditions p q) (local_cd p q)

end Curve
end ECPoints

#print axioms ECPoints.Local.FieldBase.cd
#print axioms ECPoints.Curve.local_cd
#print axioms ECPoints.Curve.open_cd
#print axioms ECPoints.Curve.scalar_vanishing_at
