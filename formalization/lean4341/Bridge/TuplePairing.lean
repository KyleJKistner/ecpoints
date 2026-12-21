import Bridge.LocalTupleKummer

/-!
# Pairing first moments by a translation-invariant kernel

For zero-sum families x and y, the square weight (i−j)² pairs them by
−2 times the pairing of their first moments. The two square terms
disappear separately. The weight is unchanged by joint translation so
it can be used on the cyclically permuted theta cochains.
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

namespace Twist
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
  (χ : Additive (GLoc q) →+ Fin p.val)
local notation "V" => Leaf p
local notation "k" => ZMod p
local notation "I" => Fin p.val
local notation "Z" => placeCycles (localRep E p q) (𝓝)

section Algebra

variable {R A D ι : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup D] [Module R D] [Fintype ι]

lemma expand (f : A →ₗ[R] D →ₗ[R] R) (a b : ι → R) (x : ι → A) (y : ι → D) :
    (∑ i, ∑ j, (a i * b j) * f (x i) (y j)) = f (∑ i, a i • x i) (∑ j, b j • y j) := by
  rw [map_sum f,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul f,LinearMap.smul_apply,map_sum,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,mul_assoc]

lemma square (f : A →ₗ[R] D →ₗ[R] R) (a : ι → R) {x : ι → A} {y : ι → D}
    (hx : ∑ i, x i = 0) (hy : ∑ j, y j = 0) :
    (∑ i, ∑ j, (a i - a j)^2 * f (x i) (y j)) =
      -2 * f (∑ i, a i • x i) (∑ j, a j • y j) := by
  have h (i j : ι) : (a i - a j)^2 * f (x i) (y j) =
      (a i ^ 2 * (1:R)) * f (x i) (y j) +
        (1 * a j ^ 2) * f (x i) (y j) +
        -2 * ((a i * a j) * f (x i) (y j)) := by ring
  simp only [h,Finset.sum_add_distrib,← Finset.mul_sum _ _ (-2:R)]
  rw [expand f (fun i => a i ^ 2) (fun _ => 1),expand f (fun _ => 1)
    (fun i => a i ^ 2),expand f a a]
  simp only [one_smul,hx,hy,map_zero,LinearMap.zero_apply,zero_add]

lemma character_sum {M : Type*} [CommMonoid M] (r : AddChar R M) (f : ι → R) :
    (∏ i, r (f i)) = r (∑ i, f i) := by
  classical
  suffices h : ∀ s : Finset ι, (∏ i ∈ s, r (f i)) = r (∑ i ∈ s, f i) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty,AddChar.map_zero_eq_one]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,ih,AddChar.map_add_eq_mul]

lemma double_shift {n : ℕ} [NeZero n] {M : Type*} [CommMonoid M]
    (a : Fin n) (f : Fin n → Fin n → M) :
    (∏ i, ∏ j, f (i-a) (j-a)) = ∏ i, ∏ j, f i j := by
  have e (i) : (∏ j, f (i-a) (j-a)) = ∏ j, f (i-a) j :=
    Equiv.prod_comp (Equiv.subRight a) (f (i-a))
  simp only [e]
  exact Equiv.prod_comp (Equiv.subRight a) (fun i => ∏ j, f i j)

end Algebra

lemma total_shift (c : I) (L : Module.End k V) {y : I → V} (hy : ∑ i, y i = 0) :
    (∑ i, L (y (i-c))) = 0 := by
  rw [← map_sum,show (∑ i, y (i-c)) = 0 from
    (Equiv.sum_comp (Equiv.subRight c) y).trans hy,map_zero]

lemma moment_shift (c : I) (L : Module.End k V) {y : I → V} (hy : ∑ i, y i = 0) :
    (∑ i, ZMod.finEquiv p.val i • L (y (i-c))) =
      L (∑ i, ZMod.finEquiv p.val i • y i) := by
  rw [map_sum]
  simp only [map_smul]
  rw [← Equiv.sum_comp (Equiv.subRight c)
    (fun i => ZMod.finEquiv p.val i • L (y i))]
  simp only [Equiv.subRight_apply,map_sub,sub_smul,Finset.sum_sub_distrib,← Finset.smul_sum]
  rw [total_shift p c L hy,smul_zero,sub_zero]

def weight (i j : I) : ℕ := ((ZMod.finEquiv p.val i - ZMod.finEquiv p.val j)^2).val

lemma weight_shift (i j c : I) : weight p (i-c) (j-c) = weight p i j := by
  simp only [weight,map_sub,sub_sub_sub_cancel_right]

lemma weighted_sum (f : V →ₗ[k] Module.Dual k V) (r : k) (x y : I → V)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) :
    (∑ i, ∑ j, weight p i j • (r * f (x i) (y j))) =
      (r * -2) * f (∑ i, ZMod.finEquiv p.val i • x i) (∑ j, ZMod.finEquiv p.val j • y j) := by
  have h (i j : I) : weight p i j • (r * f (x i) (y j)) =
      r * ((ZMod.finEquiv p.val i - ZMod.finEquiv p.val j)^2 * f (x i) (y j)) := by
    rw [weight,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_left_comm]
  simp only [h,← Finset.mul_sum]
  rw [square f (ZMod.finEquiv p.val) hx hy,mul_assoc]

end Twist
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.square
#print axioms ECPoints.PadicChart.Twist.weighted_sum
