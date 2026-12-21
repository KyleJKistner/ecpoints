import Bridge.PowerDivision
import Bridge.PowerPoints
import Bridge.TupleHigherTheta

/-!
# Galois motions through the full division factor

The order of the chosen character can be smaller than the index set.
Motion in the p^(m+1)-torsion lift maps to the actual prescribed local
cocycle in the π^m-kernel through H.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 155000
namespace ECPoints.Global.PrimitivePair
open Selmer Primitive KummerPreimage Function Filter Topology
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open OAI.NumberTheory.Transcendence Modularity Arith Arith.LocalCoh
open ECPoints.Curve ECPoints.Local.Unramified
open ECPoints.RelativeTwist (kernel Tuples translate)
open ECPoints.PadicChart
open ECPoints.PadicChart.TupleLevel (tor symbol killed symbol_swap weil_law)
open scoped Fin.CommRing Classical ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes) (a m : ℕ)
  (χ : Additive (GLoc q) →+ Fin (p.val^(a+1)))
local notation "A" => localGeom E q
local notation "c" => pow_succ p.val a
local notation "M" => Tuples (kernel (pow_succ p.val a)) (localGeom E q)
local notation "L" => tor (localGeom E q) (p.val^(m+1))
local notation "W" => Tuples (kernel (pow_succ p.val a)) (tor (localGeom E q) (p.val^(m+1)))
local notation "N" => p.val^(m+1)
local notation "jQ" => Rat.castHom (QL q)
local notation "eN" => symbol E (N) jQ
local notation "I" => Fin (p.val^(a+1))
local notation "U" => RelativeTwist.action (kernel (pow_succ p.val a)) (Curve.localAction E q) χ
local notation "G" => GLoc q
local notation "K" => Arith.Local.Qpbar q
local notation "b" => pair (pow_succ p.val a) (eN) m


omit [E.IsElliptic] in
lemma move_exists (g : G) (x : W) :
    ∃ y : W, up (c) m y = (U) g (up (c) m x) :=
  up_of_killed _ _ _ (by rw [← map_nsmul,← map_nsmul,killed_all,map_zero,map_zero])

def move (g : G) (x : W) : W := (move_exists E p q a m χ g x).choose

omit [E.IsElliptic] in
lemma up_move (g : G) (x : W) : up (c) m (move E p q a m χ g x) = (U) g (up (c) m x) :=
  (move_exists E p q a m χ g x).choose_spec

omit [E.IsElliptic] in
lemma move_val (g : G) (x : W) (i : I) :
    ((move E p q a m χ g x).val i).val =
      Curve.localAction E q g ((x.val (i-χ (.ofMul g))).val) :=
  (congrFun (congrArg Subtype.val (up_move E p q a m χ g x)) i).trans
    (RelativeTwist.action_apply _ _ _ _ _ _)

omit [E.IsElliptic] in
lemma move_D (g : G) (x : W) :
    D (c) m (move E p q a m χ g x) = move E p q a m χ g (D (c) m x) := by
  apply up_inj (c) m
  rw [up_D,up_move,up_move,up_D]
  exact (map_D (c) ((U) g) (RelativeTwist.commute _ _ _ 1 g) m _).symm

omit [E.IsElliptic] in
lemma move_H (g : G) (x : W) :
    up (c) m (H (c) m (move E p q a m χ g x)) = (U) g (up (c) m (H (c) m x)) := by
  rw [up_H,up_move,up_H]
  exact (map_H (c) ((U) g) (RelativeTwist.commute _ _ _ 1 g) m _).symm


structure Lift where
  point : M
  w : G → W
  motion : ∀ g : G, up (c) m (w g) = (U) g point - point

lemma lift_of_kummer {z : G → M} (hz : Principal (U) z)
    (kill : ∀ g, (pi (c) ^ m) (z g) = 0) :
    ∃ P : Lift E p q a m χ, ∀ g, up (c) m (H (c) m (P.w g)) = z g := by
  obtain ⟨x,hx⟩ := hz
  obtain ⟨y,hy⟩ := onto (c) m (PowerLocal.divisible E p q a) x
  have h (g : G) : H (c) m ((U) g y - y) = z g := by
    rw [map_sub]
    exact (congrArg₂ (· - ·) ((map_H (c) ((U) g)
      (RelativeTwist.commute _ _ _ 1 g) m y).symm.trans
      (congrArg ((U) g) hy)) hy).trans (congrFun hx g)
  have h₀ (g : G) : (N) • ((U) g y - y) = 0 := by
    rw [← pi_H (c) m,h]
    exact kill g
  choose w hw using fun g => up_of_killed (c) m _ (h₀ g)
  refine ⟨⟨y,w,hw⟩,fun g => ?_⟩
  change up (c) m (H (c) m (w g)) = _
  rw [up_H,hw,h]

namespace Lift
variable {E p q a m χ} (P : Lift E p q a m χ)

def second : Lift E p q a m χ where
  point := D (c) m P.point
  w g := D (c) m (P.w g)
  motion g := by
    rw [up_D,P.motion,map_sub]
    exact congrArg₂ (· - ·) (map_D (c) ((U) g)
      (RelativeTwist.commute _ _ _ 1 g) m P.point).symm rfl

omit [E.IsElliptic] in
lemma lc (hc : LC₁ (𝓝) (fun g => χ (.ofMul g))) : IsLocallyConstant P.w := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [PowerLocal.orbit E p q a χ hc P.point g] with h hh
  apply up_inj (c) m
  rw [P.motion,P.motion,hh]


omit [E.IsElliptic] in
lemma point_move (g : G) (i : I) :
    localAction E q g (P.point.val (i-χ (.ofMul g))) =
      P.point.val i + ((P.w g).val i).val := by
  have t := sub_eq_iff_eq_add'.mp (P.motion g).symm
  exact (RelativeTwist.action_apply _ _ _ _ _ _).symm.trans
    (congrFun (congrArg Subtype.val t) i)

omit [E.IsElliptic] in
lemma step (g h : G) :
    P.w (g*h) = P.w g + move E p q a m χ g (P.w h) := by
  apply up_inj (c) m
  rw [P.motion,map_add,up_move,P.motion,P.motion,map_mul,map_sub]
  change (U) g ((U) h P.point) - P.point = _
  abel

end Lift
end ECPoints.Global.PrimitivePair

#print axioms ECPoints.Global.PrimitivePair.lift_of_kummer
#print axioms ECPoints.Global.PrimitivePair.Lift.step
