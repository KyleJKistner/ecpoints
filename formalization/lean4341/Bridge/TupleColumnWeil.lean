import Bridge.TupleKummerImage
import Bridge.TupleColumns

/-!
# Exact Weil coordinates of the higher pairing

For the archived column F^m j(T) the unscaled pairing against y
is e_(p^m)(T,y_{−1}). In particular it is exactly the usual Weil
pairing on the first diagonal kernel, with no scalar uncertainty.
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
variable {p : ℕ} [NeZero p] {A C : Type*} [AddCommGroup A] [AddCommGroup C] {m : ℕ}
local notation "T" => tor A (period p m)
local notation "W" => source p A m

def readAt (i : Fin p) : level p A m →+ tor A (p^m) :=
  AddMonoidHom.mk' (fun y => ⟨y.val.val i,AddMonoidHom.mem_ker.mpr (by
    erw [AddMonoid.End.natCast_apply]
    exact congrFun (congrArg Subtype.val (level_pow y)) i)⟩)
    (fun _ _ => rfl)

lemma H_p (y : Tuples p A) : H p A m y = p • (factor p A ^ m) y := by
  rw [H,D,pow_succ',← mul_assoc,pi_factor,mul_apply,AddMonoid.End.natCast_apply]

lemma read_project (y : W) (i : Fin p) :
    (readAt i (project y)).val = p • (((factor p T ^ m) y).val i).val := by
  change (H p A m (up y)).val i = _
  erw [H_p,← pow_map up (map_factor up up_rot) m y]
  rfl

lemma source_spike (e : T →+ T →+ C) (x : T) (y : W) :
    raw p e m (spikeMap p T x) y = e x (p • ((factor p T ^ m) y).val (-1)) := by
  rw [raw_apply,product_spike]
  change e x ((H p T m y).val (-1)) = _
  rw [H_p]
  rfl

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

lemma tor_lift (x : tor A (p.val^m)) :
    ∃ y : tor A N, p.val • y.val = x.val := by
  obtain ⟨z,hz⟩ := (Reef.geometry.fibrous (spread E (QL q))).divide p.property.ne_zero x.val
  have h : N • z = 0 := by
    unfold period
    rw [pow_succ',mul_nsmul,show p.val • z = x.val from hz]
    exact killed x
  exact ⟨⟨z,AddMonoidHom.mem_ker.mpr (by erw [AddMonoid.End.natCast_apply]; exact h)⟩,hz⟩

theorem column_pair (x : tor A (p.val^m)) (y : L) :
    b (column x) y = symbol E (p.val^m) jQ x (readAt (-1) y) := by
  obtain ⟨v,rfl⟩ := project_surjective (divide_tuple E p q) y
  obtain ⟨t,ht⟩ := tor_lift E p q m x
  rw [← proj_column t x ht]
  refine (form_project eN (symbol_swap E N jQ) (divide_tuple E p q) (spikeMap p.val _ t) v).trans ?_
  rw [source_spike]
  exact lower_symbol E jQ (pow_succ' p.val m : N = p.val*(p.val^m)) _ _ _ _
    ht.symm (read_project v (-1))

theorem level_power (x y : L) : (pairing E p q m x y).toMul ^ (p.val^m) = 1 := by
  have h : (p.val^m : ℕ) • y = 0 := Subtype.ext (level_pow y)
  change ((p.val^m : ℕ) • pairing E p q m x y).toMul = _
  rw [← map_nsmul,h,map_zero]
  rfl

theorem unscaled_power (x y : L) : (b x y).toMul ^ (p.val^m) = 1 := by
  have h : (p.val^m : ℕ) • y = 0 := Subtype.ext (level_pow y)
  change ((p.val^m : ℕ) • b x y).toMul = _
  rw [← map_nsmul,h,map_zero]
  rfl

variable (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) (hp : 3 ≤ p.val)

include lc hp in
theorem level_annihilator (hm : m ≠ 0) (z : G → L) (hz : Regular E p q m χ z) :
    Kummer E p q m χ z ↔
      ∀ w, Kummer E p q m χ w →
        ∃ c : G → Kˣ, IsLocallyConstant c ∧ (∀ g, c g ^ (p.val^m) = 1) ∧
        ∀ g h, c g * (atPrime p q).act g (c h) / c (g*h) =
          (pairing E p q m (z g) (J g (w h))).toMul := by
  rw [self_annihilator E p q m χ lc hp hm _ hz]
  constructor
  · exact fun h w hw => descend p q (NeZero.ne _) (h w hw) (fun _ _ => level_power E p q m _ _)
  · intro h w hw
    obtain ⟨c,c1,_,c2⟩ := h w hw
    exact ⟨c,c1,c2⟩


local notation "V" => Leaf p
local notation "d" => diagonal E p q χ

def initial (x : V) : tor A (p.val^1) :=
  ⟨localEmbed E p q x, AddMonoidHom.mem_ker.mpr (by
    erw [AddMonoid.End.natCast_apply,pow_one,embed_killed])⟩

theorem first_column (x : V) : column (initial E p q x) = d x := by
  let C := (Tate.model p).C
  let h := (Tate.data E p).prime
  let := tupleModule C h A
  let u := tupleModel C h A
  have onto' : Function.Surjective (TupleLevel.pi p.val A) := onto E p q C h
  apply Subtype.ext
  rw [column_archive C h onto',pow_one]
  apply Subtype.ext
  funext i
  change u.coord (Augment.factor C • u.embed (localEmbed E p q x)) i = localEmbed E p q x
  rw [u.factor_apply]
  have h0 : p.val • Augment.spike (localEmbed E p q x) i = 0 := by
    unfold Augment.spike
    split
    · exact embed_killed _ _ _ _
    · exact smul_zero _
  rw [h0,sub_zero]

theorem first_exact (x y : V) :
    (unscaled E p q 1 (d x) (d y)).toMul =
      EC.wei (toLocalTorsion E p q x) (toLocalTorsion E p q y) := by
  rw [← first_column E p q χ x,column_pair]
  change (Theta.base E jQ).weil (p.val^1) (Theta.project E jQ (localEmbed E p q x))
    (Theta.project E jQ (localEmbed E p q y)) = _
  rw [pow_one]
  rfl

end Twist.Higher
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.Higher.column_pair
#print axioms ECPoints.PadicChart.Twist.Higher.first_exact
#print axioms ECPoints.PadicChart.Twist.Higher.level_annihilator
