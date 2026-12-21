import Bridge.PowerMotion

/-!
# Theta coboundaries at primitive level

The theta comparison is multiplied over all N cyclic coordinates. The
second lift undergoes the block correction before taking the product.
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


variable (P Q : Lift E p q a m χ)


def term (g : G) (i : I) : Kˣ :=
  Theta.compare E N jQ (P.point.val i) (Q.point.val i)
    ((P.w g).val i).val ((Q.w g).val i).val

def theta (g : G) : Kˣ := ∏ i, term E p q a m χ P Q g i

lemma theta_lc (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) :
    IsLocallyConstant (theta E p q a m χ P Q) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(P.lc lc).eventually_eq g,(Q.lc lc).eventually_eq g] with h hp hq
  unfold theta term
  rw [hp,hq]

lemma term_act (g h : G) (i : I) :
    (atPrime p q).act g (term E p q a m χ P Q h (i-χ (.ofMul g))) =
    Theta.compare E N jQ (P.point.val i + ((P.w g).val i).val)
      (Q.point.val i + ((Q.w g).val i).val)
      ((move E p q a m χ g (P.w h)).val i).val ((move E p q a m χ g (Q.w h)).val i).val := by
  rw [← P.point_move,← Q.point_move,move_val,move_val]
  apply Units.ext
  exact (Theta.compare_act E N (g : QL q →+* QL q)
    (P.point.val (i-χ (.ofMul g))) (Q.point.val (i-χ (.ofMul g))) _ _
    (killed ((P.w h).val (i-χ (.ofMul g)))) (killed ((Q.w h).val (i-χ (.ofMul g))))).symm

lemma term_cup (g h : G) (i : I) :
    term E p q a m χ P Q g i * (atPrime p q).act g (term E p q a m χ P Q h (i-χ (.ofMul g))) /
      term E p q a m χ P Q (g*h) i =
    (eN ((P.w g).val i) ((move E p q a m χ g (Q.w h)).val i)).toMul := by
  rw [term_act,term,term,P.step,Q.step]
  exact Theta.compare_cup E N jQ (weil_law _) (P.point.val i) (Q.point.val i) _ _ _ _
    (killed ((P.w g).val i)) (killed ((Q.w g).val i))
    (killed ((move E p q a m χ g (P.w h)).val i)) (killed ((move E p q a m χ g (Q.w h)).val i))

lemma theta_cup (g h : G) :
    theta E p q a m χ P Q g * (atPrime p q).act g (theta E p q a m χ P Q h) /
      theta E p q a m χ P Q (g*h) =
      ∏ i, (eN ((P.w g).val i) ((move E p q a m χ g (Q.w h)).val i)).toMul := by
  unfold theta
  rw [← Equiv.prod_comp (Equiv.subRight (χ (.ofMul g))) (term E p q a m χ P Q h)]
  rw [map_prod,← Finset.prod_mul_distrib,← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => term_cup E p q a m χ P Q g h i



lemma theta_formula (g h : G) :
    theta E p q a m χ P Q.second g * (atPrime p q).act g (theta E p q a m χ P Q.second h) /
      theta E p q a m χ P Q.second (g*h) =
    ((b) (P.w g) (move E p q a m χ g (Q.w h))).toMul := by
  rw [theta_cup,pair,prod_sum,toMul_sum,move_D]
  rfl

theorem isotropic (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) :
    ∃ u : G → Kˣ, IsLocallyConstant u ∧ ∀ g h,
      u g * (atPrime p q).act g (u h) / u (g*h) =
        ((b) (P.w g) (move E p q a m χ g (Q.w h))).toMul :=
  ⟨theta E p q a m χ P Q.second,theta_lc E p q a m χ P Q.second lc,
    theta_formula E p q a m χ P Q⟩

end ECPoints.Global.PrimitivePair

#print axioms ECPoints.Global.PrimitivePair.isotropic
