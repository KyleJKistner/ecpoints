import Bridge.TuplePerfect

/-!
# Galois equivariance at every level

The character acts by translation on the coordinates. Simultaneous
translation leaves the product Weil pairing unchanged. The projection
onto π^m-torsion and the polar operator commute with this action.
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
local notation "B" => pairing E p q m

def rho : GLoc q →* AddMonoid.End L where
  toFun g := TupleLevel.act (U g) (commute _ _ g)
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    change U 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    change U (g*h) x.val = U g (U h x.val)
    rw [map_mul]
    rfl

omit [E.IsElliptic] in
lemma rho_val (g : GLoc q) (x : L) : (rho E p q m χ g x).val = U g x.val := rfl

omit [E.IsElliptic] in
lemma rho_orbit (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) (x : L) :
    LC₁ (𝓝) (fun g => rho E p q m χ g x) := by
  intro g
  filter_upwards [orbit E p q χ lc x.val g] with h hh
  exact Subtype.ext hh

omit [E.IsElliptic] in
lemma move_exists (g : GLoc q) (x : W) : ∃ y : W, up y = U g (up x) :=
  up_image (by rw [← map_nsmul,up_killed,map_zero])

def move (g : GLoc q) (x : W) : W := (move_exists E p q m χ g x).choose

omit [E.IsElliptic] in
lemma up_move (g : GLoc q) (x : W) : up (move E p q m χ g x) = U g (up x) :=
  (move_exists E p q m χ g x).choose_spec

omit [E.IsElliptic] in
lemma move_val (g : GLoc q) (x : W) (i : I) :
    ((move E p q m χ g x).val i).val =
      localAction E q g ((x.val (i-χ (.ofMul g))).val) :=
  congrFun (congrArg Subtype.val (up_move E p q m χ g x)) i

omit [E.IsElliptic] in
lemma move_polar (g : GLoc q) (x : W) :
    polar p m (move E p q m χ g x) = move E p q m χ g (polar p m x) := by
  apply up_inj
  erw [polar_map p m up up_rot,up_move,up_move,polar_map p m up up_rot,
    polar_map p m (U g) (commute _ _ g)]
  rfl

omit [E.IsElliptic] in
lemma move_project (g : GLoc q) (x : W) :
    rho E p q m χ g (TupleLevel.project x) = TupleLevel.project (move E p q m χ g x) :=
  act_project (U g) (commute _ _ g) x _ (up_move E p q m χ g x).symm

lemma move_symbol (g : GLoc q) (x y : W) (i : I) :
    (eN ((move E p q m χ g x).val i) ((move E p q m χ g y).val i)).toMul =
    (atPrime p q).act g (eN (x.val (i-χ (.ofMul g))) (y.val (i-χ (.ofMul g)))).toMul :=
  symbol_map E N jQ (g : QL q →+* QL q) jQ (Subsingleton.elim ..)
    _ _ _ _ (move_val E p q m χ g x i) (move_val E p q m χ g y i)

theorem equivariant (g : GLoc q) (x y : L) :
    (B (rho E p q m χ g x) (rho E p q m χ g y)).toMul =
      (atPrime p q).act g (B x y).toMul := by
  obtain ⟨u,rfl⟩ := project_surjective (divide_tuple E p q) x
  obtain ⟨v,rfl⟩ := project_surjective (divide_tuple E p q) y
  rw [move_project,move_project,on_source,on_source,move_polar]
  erw [map_prod ((atPrime p q).act g)]
  simp only [move_symbol]
  exact Equiv.prod_comp (Equiv.subRight (χ (.ofMul g)))
    (fun i => (atPrime p q).act g (eN (u.val i) ((polar p m v).val i)).toMul)

end Twist.Higher
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.Higher.equivariant
