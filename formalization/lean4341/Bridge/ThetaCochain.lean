import Bridge.CurveTheta
import Bridge.ThetaNinety

/-!
# The theta cochain of two locally principal cocycles

The geometric primitives give a continuous cochain in units.
Its coboundary is the actual Weil cup product.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5600

namespace ECPoints.Curve
open OAI.NumberTheory.Transcendence Modularity Arith Arith.LocalCoh
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Primitive Bar ContinuousFibre ResidualRows KummerPreimage
open Filter Function
open scoped Topology ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
local notation "k" => ZMod p
local notation "V" => Leaf p
local notation "j" => Rat.castHom (QL q)
local notation "i" => localEmbed E p q

variable (A B : localGeom E q) (x y : placeCycles (localRep E p q) (𝓝))

def thetaCochain (g : GLoc q) : (Arith.Local.Qpbar q)ˣ :=
  Theta.compare E p.val j A B (i (x.val g)) (i (y.val g))

theorem theta_lc : IsLocallyConstant (thetaCochain E p q A B x y) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [x.property.1 g,y.property.1 g] with h hx hy
  change x.val h = x.val g at hx
  change y.val h = y.val g at hy
  rw [thetaCochain,thetaCochain,hx,hy]

theorem theta_step (g h : GLoc q) :
    i (x.val (g*h)) = i (x.val g) + i (localRep E p q g (x.val h)) := by
  have e := congrFun (congrFun x.property.2 g) h
  change localRep E p q g (x.val h) - x.val (g*h) + x.val g = 0 at e
  rw [← map_add]
  apply congrArg i
  symm
  apply sub_eq_zero.mp
  exact (show _ = localRep E p q g (x.val h) - x.val (g*h) + x.val g by abel).trans e

theorem theta_translate (hx : delta (localAction E q) A = localEmbed E p q ∘ x.val)
    (g : GLoc q) : localAction E q g A = A + i (x.val g) := by
  have e : localAction E q g A - A = i (x.val g) := congrFun hx g
  rw [← e]
  abel

variable (hx : delta (localAction E q) A = localEmbed E p q ∘ x.val)
  (hy : delta (localAction E q) B = localEmbed E p q ∘ y.val)
include hx hy

theorem theta_action (g h : GLoc q) :
    (atPrime p q).act g (thetaCochain E p q A B x y h) =
    Theta.compare E p.val j (A + i (x.val g)) (B + i (y.val g))
      (i (localRep E p q g (x.val h))) (i (localRep E p q g (y.val h))) := by
  rw [← theta_translate E p q A x hx,← theta_translate E p q B y hy,
    embed_action,embed_action]
  apply Units.ext
  exact (Theta.compare_act E p.val (g : QL q →+* QL q) A B _ _
    (embed_killed E p q _) (embed_killed E p q _)).symm

theorem theta_cup (g h : GLoc q) :
    thetaCochain E p q A B x y g * (atPrime p q).act g (thetaCochain E p q A B x y h) /
      thetaCochain E p q A B x y (g*h) =
    EC.wei (toLocalTorsion E p q (x.val g)) (toLocalTorsion E p q (localRep E p q g (y.val h))) := by
  rw [theta_action E p q A B x y hx hy,thetaCochain,thetaCochain,
    theta_step E p q x,theta_step E p q y]
  exact Theta.compare_cup E p.val j (local_weil_law E p q) A B _ _ _ _
    (embed_killed E p q _) (embed_killed E p q _) (embed_killed E p q _) (embed_killed E p q _)

end ECPoints.Curve

#print axioms ECPoints.Curve.theta_lc
#print axioms ECPoints.Curve.theta_cup
