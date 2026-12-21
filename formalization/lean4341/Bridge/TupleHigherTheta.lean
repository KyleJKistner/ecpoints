import Bridge.TupleCoboundary

/-!
# Kummer cups at every power of the rotation isogeny

Lift the primitive x through H = π D. Its Galois differences lie in
the N-torsion tuples because π^m H = N. Use the diagonal product of
the theta terms at the first lift and D times the second lift. The
two simultaneous translations reindex one finite product.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
namespace ECPoints.PadicChart
open Filter Topology

set_option synthInstance.maxHeartbeats 180000
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Selmer.SwitchRing.Frame Arithmetic KummerPreimage Primitive
open Selmer.ResidualRows Selmer.Bar Selmer.ContinuousFibre Selmer.FibreSubgroup
open ECPoints.Curve ECPoints.Local.Unramified
open scoped Fin.NatCast ECPoints.Tate

open OAI.NumberTheory.Transcendence Modularity Arith Arith.LocalCoh
open ArithDual ArithDual.Audit
open scoped Fin.CommRing

open Module
namespace Twist.Higher
open TupleLevel
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes) (m : ℕ)
  (χ : Additive (GLoc q) →+ Fin p.val)
local notation "A" => localGeom E q
local notation "M" => Tuples p.val A
local notation "L" => level p.val A m
local notation "W" => source p.val A m
local notation "N" => period p.val m
local notation "jQ" => Rat.castHom (QL q)
local notation "eN" => symbol E N jQ
local notation "I" => Fin p.val
local notation "U" => localU E p q χ
local notation "G" => GLoc q
local notation "K" => Arith.Local.Qpbar q
local notation "J" => rho E p q m χ
local notation "b" => unscaled E p q m

structure Lift where
  point : M
  a : G → W
  motion : ∀ g : G, up (a g) = U g point - point

lemma lift_of_kummer {z : G → L} (hz : Kummer E p q m χ z) :
    ∃ P : Lift E p q m χ, ∀ g, TupleLevel.project (P.a g) = z g := by
  obtain ⟨x,hx⟩ := hz
  obtain ⟨y,hy⟩ := H_onto (divide_tuple E p q) m x
  have h (g : G) : H p.val A m (U g y - y) = (z g).val := by
    rw [map_sub]
    exact (congrArg₂ (· - ·) ((map_H (U g) (commute _ _ g) m y).symm.trans
      (congrArg (U g) hy)) hy).trans (hx g)
  have h0 (g : G) : N • (U g y - y) = 0 := by
    erw [← H_killed,h]
    exact (z g).property
  choose a ha using fun g => up_image (h0 g)
  exact ⟨⟨y,a,ha⟩,fun g => Subtype.ext
    ((congrArg (H p.val A m) (ha g)).trans (h g))⟩

namespace Lift
variable {E p q m χ} (P : Lift E p q m χ)

def second : Lift E p q m χ where
  point := D p.val (localGeom E q) m P.point
  a g := D p.val _ m (P.a g)
  motion g := by
    erw [map_D up up_rot,P.motion,map_sub,map_D (localU E p q χ g) (commute _ _ g)]
    rfl

omit [E.IsElliptic] in
lemma lc (hc : LC₁ (𝓝) (fun g => χ (.ofMul g))) : IsLocallyConstant P.a := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [orbit E p q χ hc P.point g] with h hh
  apply up_inj
  rw [P.motion,P.motion,hh]

omit [E.IsElliptic] in
lemma point_move (g : GLoc q) (i : Fin p.val) :
    localAction E q g (P.point.val (i-χ (.ofMul g))) =
      P.point.val i + ((P.a g).val i).val := by
  have h := P.motion g
  have ht := (sub_eq_iff_eq_add'.mp h.symm)
  exact congrFun (congrArg Subtype.val ht) i

omit [E.IsElliptic] in
lemma step (g h : GLoc q) :
    P.a (g*h) = P.a g + move E p q m χ g (P.a h) := by
  apply up_inj
  rw [P.motion,map_add,up_move,P.motion,P.motion,delta_step]
end Lift

variable (P Q : Lift E p q m χ)


def term (g : G) (i : I) : Kˣ :=
  Theta.compare E N jQ (P.point.val i) (Q.point.val i)
    ((P.a g).val i).val ((Q.a g).val i).val

def theta (g : G) : Kˣ := ∏ i, term E p q m χ P Q g i

lemma theta_lc (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) :
    IsLocallyConstant (theta E p q m χ P Q) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(P.lc lc).eventually_eq g,(Q.lc lc).eventually_eq g] with h hp hq
  unfold theta term
  rw [hp,hq]

lemma term_act (g h : G) (i : I) :
    (atPrime p q).act g (term E p q m χ P Q h (i-χ (.ofMul g))) =
    Theta.compare E N jQ (P.point.val i + ((P.a g).val i).val)
      (Q.point.val i + ((Q.a g).val i).val)
      ((move E p q m χ g (P.a h)).val i).val ((move E p q m χ g (Q.a h)).val i).val := by
  rw [← P.point_move,← Q.point_move,move_val,move_val]
  apply Units.ext
  exact (Theta.compare_act E N (g : QL q →+* QL q)
    (P.point.val (i-χ (.ofMul g))) (Q.point.val (i-χ (.ofMul g))) _ _
    (killed ((P.a h).val (i-χ (.ofMul g)))) (killed ((Q.a h).val (i-χ (.ofMul g))))).symm

lemma term_cup (g h : G) (i : I) :
    term E p q m χ P Q g i * (atPrime p q).act g (term E p q m χ P Q h (i-χ (.ofMul g))) /
      term E p q m χ P Q (g*h) i =
    (eN ((P.a g).val i) ((move E p q m χ g (Q.a h)).val i)).toMul := by
  rw [term_act,term,term,P.step,Q.step]
  exact Theta.compare_cup E N jQ (weil_law _) (P.point.val i) (Q.point.val i) _ _ _ _
    (killed ((P.a g).val i)) (killed ((Q.a g).val i))
    (killed ((move E p q m χ g (P.a h)).val i)) (killed ((move E p q m χ g (Q.a h)).val i))

lemma theta_cup (g h : G) :
    theta E p q m χ P Q g * (atPrime p q).act g (theta E p q m χ P Q h) /
      theta E p q m χ P Q (g*h) =
      ∏ i, (eN ((P.a g).val i) ((move E p q m χ g (Q.a h)).val i)).toMul := by
  unfold theta
  rw [← Equiv.prod_comp (Equiv.subRight (χ (.ofMul g))) (term E p q m χ P Q h)]
  rw [map_prod,← Finset.prod_mul_distrib,← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => term_cup E p q m χ P Q g h i


omit [E.IsElliptic] in
lemma move_D (g : G) (x : W) :
    D p.val _ m (move E p q m χ g x) = move E p q m χ g (D p.val _ m x) := by
  apply up_inj
  erw [map_D up up_rot,up_move,up_move,map_D up up_rot,
    map_D (U g) (commute _ _ g)]
  rfl

lemma theta_formula (g h : G) :
    theta E p q m χ P Q.second g * (atPrime p q).act g (theta E p q m χ P Q.second h) /
      theta E p q m χ P Q.second (g*h) =
    (b (TupleLevel.project (P.a g)) (J g (TupleLevel.project (Q.a h)))).toMul := by
  rw [theta_cup,move_project,source_formula,move_D]
  rfl

variable (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

include lc in
theorem isotropic {z : G → L} (hz : Kummer E p q m χ z) : Test E p q m χ z := by
  intro w hw
  obtain ⟨X,hX⟩ := lift_of_kummer E p q m χ hz
  obtain ⟨Y,hY⟩ := lift_of_kummer E p q m χ hw
  refine ⟨theta E p q m χ X Y.second,theta_lc E p q m χ X Y.second lc,fun g h => ?_⟩
  rw [theta_formula,hX,hY]

include lc in
theorem primitive {z w : G → L} (hz : Kummer E p q m χ z) (hw : Kummer E p q m χ w) :
    ∃ c : G → Kˣ, IsLocallyConstant c ∧ (∀ g, c g ^ N = 1) ∧
      ∀ g h, c g * (atPrime p q).act g (c h) / c (g*h) =
        (b (z g) (J g (w h))).toMul :=
  descend p q (NeZero.ne N) (isotropic E p q m χ lc hz w hw) (fun _ _ => unscaled_pow E p q m _ _)

end Twist.Higher
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.Higher.theta_formula
#print axioms ECPoints.PadicChart.Twist.Higher.isotropic
#print axioms ECPoints.PadicChart.Twist.Higher.primitive
