import Bridge.TupleLower

/-!
# The residual comparison for the all-level pairing

On the diagonal first kernel the unscaled pairing is a nonzero
multiple of the residual determinant, in the standard basis. This
comparison makes the verified residual Tate duality available at
the bottom of the induction without changing its normalization.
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
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
  (χ : Additive (GLoc q) →+ Fin p.val)
local notation "A" => localGeom E q
local notation "M" => Tuples p.val A
local notation "L" => level p.val A 1
local notation "I" => Fin p.val
local notation "U" => localU E p q χ
local notation "G" => GLoc q
local notation "K" => Arith.Local.Qpbar q
local notation "J" => rho E p q 1 χ
local notation "b" => unscaled E p q 1
local notation "k" => ZMod p
local notation "V" => Leaf p
local notation "Z" => placeCycles (localRep E p q) (𝓝)

def diagonal : V ≃+ L := by
  let t := diag E p q χ
  let f : V →+ L := t.i.codRestrict _ fun x => by
    apply AddMonoidHom.mem_ker.mpr
    erw [pow_one]
    exact Subtype.ext (funext fun _ => sub_self _)
  refine AddEquiv.ofBijective f ⟨fun x y h => t.injective (congrArg Subtype.val h),?_⟩
  intro y
  have hy : phi E p q y.val = 0 := by
    have h := AddMonoidHom.mem_ker.mp y.property
    erw [pow_one] at h
    exact h
  obtain ⟨x,hx⟩ := full E p q χ (Tate.model p).C (Tate.data E p).prime y.val hy
  exact ⟨x,Subtype.ext hx⟩

local notation "d" => diagonal E p q χ

lemma diagonal_val (x : V) : (d x).val = (diag E p q χ).i x := rfl

lemma diagonal_act (g : G) (x : V) :
    d (localRep E p q g x) = J g (d x) :=
  Subtype.ext ((diag E p q χ).act g x)

lemma diagonal_shift (x : V) : shift p.val A 1 (d x) = d x := rfl

lemma diagonal_skew (x y : V) : b (d x) (d y) = -b (d y) (d x) := by
  have h : ((-shift p.val A 1) ^ (1+1)) (d x) = d x := by
    rw [even_neg_apply _ (by exact ⟨1,rfl⟩),pow_two,mul_apply,diagonal_shift,diagonal_shift]
  rw [transpose,h]

lemma diagonal_pow (x y : V) : (b (d x) (d y)).toMul ^ p.val = 1 := by
  have h : p.val • y = 0 := by rw [← Nat.cast_smul_eq_nsmul k,ZMod.natCast_self,zero_smul]
  change (p.val • (b (d x) (d y))).toMul = _
  rw [← map_nsmul,← map_nsmul,h,map_zero,map_zero]
  rfl

def scalar (x y : V) : k :=
  (Base.exists_root q p (diagonal_pow E p q χ x y)).choose

local notation "r" => scalar E p q χ

lemma root_scalar (x y : V) : Base.root q p (r x y) = (b (d x) (d y)).toMul :=
  (Base.exists_root q p (diagonal_pow E p q χ x y)).choose_spec

lemma scalar_add (x y z : V) : r (x+y) z = r x z + r y z := by
  apply Base.inj_root q p
  rw [AddChar.map_add_eq_mul,root_scalar,root_scalar,root_scalar,map_add,map_add,AddMonoidHom.add_apply]
  rfl

lemma scalar_add' (x y z : V) : r x (y+z) = r x y + r x z := by
  apply Base.inj_root q p
  rw [AddChar.map_add_eq_mul,root_scalar,root_scalar,root_scalar,map_add,map_add]
  rfl

lemma scalar_skew (x y : V) : r x y = -r y x := by
  apply Base.inj_root q p
  rw [AddChar.map_neg_eq_inv,root_scalar,root_scalar,diagonal_skew]
  rfl

lemma scalar_alt (hp : 3 ≤ p.val) (x : V) : r x x = 0 := by
  apply (mul_eq_zero.mp (show (2 : k) * r x x = 0 from ?_)).resolve_left (Frames.two_ne hp)
  rw [two_mul]
  exact eq_neg_iff_add_eq_zero.mp (scalar_skew E p q χ x x)

def residualForm : V →ₗ[k] V →ₗ[k] k :=
  AddMonoidHom.toZModLinearMap p.val <|
    AddMonoidHom.mk'
      (fun x => AddMonoidHom.toZModLinearMap p.val <|
        AddMonoidHom.mk' (r x) (scalar_add' E p q χ x))
      (fun x y => LinearMap.ext (scalar_add E p q χ x y))

def coordinates : Coordinates p := LinearEquiv.finTwoArrow k k

lemma scalar_volume (hp : 3 ≤ p.val) (x y : V) :
    r x y = r (Pi.single 0 1) (Pi.single 1 1) * (volume p (coordinates p)).pair x y := by
  rw [mul_comm]
  exact alternating_coordinates (LinearEquiv.refl k V) (residualForm E p q χ)
    (scalar_alt E p q χ hp) x y


lemma scalar_ne_zero (hp : 3 ≤ p.val) : r (Pi.single 0 1) (Pi.single 1 1) ≠ 0 := by
  intro h
  let x : V := Pi.single 0 1
  have hz : b (d x) = 0 := by
    apply AddMonoidHom.ext
    intro u
    obtain ⟨y,rfl⟩ := (d).surjective u
    apply Additive.toMul.injective
    rw [← root_scalar,scalar_volume E p q χ hp,h,zero_mul,AddChar.map_zero_eq_one]
    rfl
  have hx : x = 0 := (d).injective ((unscaled_perfect E p q 1).injective
    (by rw [hz,map_zero,map_zero]))
  have e : x 0 = 0 := congrFun hx 0
  simp [x] at e

theorem diagonal_comparison (hp : 3 ≤ p.val) :
    ∃ u : k, u ≠ 0 ∧ ∀ x y : V, (b (d x) (d y)).toMul =
      Base.root q p (u * (volume p (coordinates p)).pair x y) := by
  refine ⟨_,scalar_ne_zero E p q χ hp,fun x y => ?_⟩
  rw [← root_scalar,scalar_volume E p q χ hp]

end Twist.Higher
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.Higher.diagonal_comparison
