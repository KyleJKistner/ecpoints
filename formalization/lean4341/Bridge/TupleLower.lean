import Bridge.TupleHigherTheta
import Bridge.TupleTransition

/-!
# Lowering the finite twist pairing

Write J = −R, where R is rotation. The unscaled Weil pairing
satisfies b_(m+1)(y,i x) = b_m(π y,x) and
b_(m+1)(i x,J y) = b_m(x,π y). Here i is inclusion. The
distinction between J and the identity matters for the second law.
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

namespace TupleLevel
section LowerSymbol
variable {K : Type} [Field K] [CharZero K]
  (E : WeierstrassCurve ℚ) [E.IsElliptic] (i : ℚ →+* K)

lemma lower_weil {n t s : ℕ} (hs : s = t*n) (h : s ≠ 0)
    (P Q : (Theta.base E i).torsion s) :
    (Theta.base E i).weil n (t • P.val) (t • Q.val) = EC.wei P Q ^ t := by
  subst s
  let _ : EC.LevelWeilTheory := EC.LevelWeilTheory.assemblyStep
  exact EC.LevelWeilTheory.lower _ t n h P Q

lemma lower_symbol {n t s : ℕ} [NeZero n] [NeZero s] (hs : s = t*n)
    (x y : tor (Pt (E.map i)) s) (u v : tor (Pt (E.map i)) n)
    (hx : u.val = t • x.val) (hy : v.val = t • y.val) :
    symbol E s i x (t • y) = symbol E n i u v := by
  rw [map_nsmul]
  apply Additive.toMul.injective
  change EC.wei (toTorsion E s i x) (toTorsion E s i y) ^ t =
    (Theta.base E i).weil n (Theta.project E i u.val) (Theta.project E i v.val)
  rw [hx,hy,map_nsmul,map_nsmul]
  exact (lower_weil E i hs (NeZero.ne s) _ _).symm
end LowerSymbol

lemma D_succ {A : Type*} [AddCommGroup A] {p : ℕ} [NeZero p] (m : ℕ) (y : Tuples p A) :
    D p A (m+1) (pi p A y) = p • D p A m y := by
  rw [← mul_apply,D_step,mul_apply,AddMonoid.End.natCast_apply,map_nsmul]

lemma J_lower {A : Type*} [AddCommGroup A] {p : ℕ} [NeZero p] (m : ℕ)
    (x : level p A (m+1)) :
    lower ((-shift p A (m+1)) x) = (-shift p A m) (lower x) := by
  apply Subtype.ext
  change pi p A (-rotate p A x.val) = -rotate p A (pi p A x.val)
  rw [map_neg]
  exact congrArg Neg.neg (map_pi (rotate p A) (fun _ => rfl) _).symm

end TupleLevel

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
local notation "L₁" => level p.val A (m+1)
local notation "W₁" => source p.val A (m+1)
local notation "N₁" => period p.val (m+1)
local notation "J₁" => rho E p q (m+1) χ
local notation "b₁" => unscaled E p q (m+1)

lemma lower_source (x y : W₁) :
    b₁ (TupleLevel.project x) (TupleLevel.project (TupleLevel.pi p.val _ y)) =
      b (TupleLevel.project (TupleLevel.reduce x)) (TupleLevel.project (TupleLevel.reduce y)) := by
  apply Additive.toMul.injective
  rw [source_formula,source_formula]
  apply Finset.prod_congr rfl
  intro i _
  rw [D_succ,← reduce_D]
  exact congrArg Additive.toMul (lower_symbol E jQ period_step (x.val i)
    ((D p.val _ m y).val i) _ _ (reduce_val x i) (reduce_val (D p.val _ m y) i))

theorem lower_right (x : L₁) (y : L) : b₁ x (incl y) = b (lower x) y := by
  obtain ⟨s,rfl⟩ := project_surjective (divide_tuple E p q) x
  obtain ⟨t,rfl⟩ := project_surjective (divide_tuple E p q) y
  obtain ⟨u,rfl⟩ := reduce_onto (divide_tuple E p q) t
  rw [lower_project,incl_project,lower_source]

theorem transpose (x y : L) :
    b x y = -b y (((-shift p.val A m)^(m+1)) x) :=
  transposition eN (symbol_swap E N jQ) (divide_tuple E p q) x y

theorem J_invariant (x y : L) :
    b ((-shift p.val A m) x) ((-shift p.val A m) y) = b x y := by
  change b (-(shift p.val A m x)) (-(shift p.val A m y)) = _
  rw [map_neg,map_neg,AddMonoidHom.neg_apply,neg_neg]
  exact shift_invariant eN (symbol_swap E N jQ) (divide_tuple E p q) x y

theorem lower_left (x : L) (y : L₁) :
    b₁ (incl x) ((-shift p.val A (m+1)) y) = b x (lower y) := by
  rw [transpose E p q (m+1),J_incl,lower_right,J_lower,pow_succ' _ (m+1),
    mul_apply,J_invariant]
  exact (transpose E p q m x (lower y)).symm

end Twist.Higher
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.Higher.lower_right
#print axioms ECPoints.PadicChart.Twist.Higher.lower_left
