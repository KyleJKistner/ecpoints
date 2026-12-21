import Bridge.TupleResidualTest
import Bridge.TupleSteps

/-!
# The Kummer image equals its cup annihilator at every finite level

Induct using adjacent powers of π. For a cocycle passing all tests,
π times that cocycle is Kummer by the previous case. Subtract an
actual Kummer lift. The difference is killed pointwise by π, so it
comes by inclusion from the previous kernel. Testing it against the
−R translates of lifts gives the other lower-level test. The argument
uses local Tate duality only for the residual group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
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

variable (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) (hp : 3 ≤ p.val)

include lc hp in
theorem self_test (hm : m ≠ 0) (z : G → L) (hz : Regular E p q m χ z) :
    Kummer E p q m χ z ↔ Test E p q m χ z := by
  refine ⟨isotropic E p q m χ lc,?_⟩
  induction m with
  | zero => exact (hm rfl).elim
  | succ m ih =>
    intro ht
    by_cases h : m = 0
    · subst m
      exact base_test E p q χ lc hp z hz ht
    · have hr := regular_lower E p q m χ hz
      have hk := ih h _ hr (test_lower E p q m χ ht)
      obtain ⟨v,hv,hv'⟩ := kummer_lift E p q m χ hk
      have hl := regular_sub E p q (m+1) χ hz (regular E p q (m+1) χ lc hv)
      have hs := test_sub E p q (m+1) χ ht (isotropic E p q (m+1) χ lc hv)
      have h0 : TupleLevel.lower ∘ (z-v) = 0 := by
        funext g
        change TupleLevel.lower (z g - v g) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr (congrFun hv'.symm g)
      obtain ⟨w,hw⟩ := factor_cycle E p q m h (z-v) h0
      rw [← hw] at hl hs
      have kw := ih h w (regular_incl E p q m χ hl) (test_incl E p q m χ hs)
      have kt := (kummer_incl E p q m χ w).mpr kw
      rw [hw] at kt
      have hsum := kummer_add E p q (m+1) χ kt hv
      rwa [sub_add_cancel] at hsum


local notation "S" => shift p.val A m
local notation "B" => pairing E p q m

omit [E.IsElliptic] in
lemma kummer_shift (n : ℕ) {w : G → L} (hw : Kummer E p q m χ w) :
    Kummer E p q m χ ((S ^ n) ∘ w) := by
  obtain ⟨x,hx⟩ := hw
  refine ⟨(rotate p.val A ^ n) x,fun g => ?_⟩
  change U g ((rotate p.val A ^ n) x) - _ = ((S ^ n) (w g)).val
  rw [shift_pow_val,← hx,map_sub]
  exact congrArg (· - (rotate p.val A ^ n) x) (pow_map (U g) (commute _ _ g) n x)

omit [E.IsElliptic] in
lemma pre_shift (n : ℕ) {w : G → L} (hw : Kummer E p q m χ w) :
    ∃ v : G → L, Kummer E p q m χ v ∧ (S ^ n) ∘ v = w := by
  refine ⟨_,kummer_shift E p q m χ ((p.val-1)*n) hw,?_⟩
  have h : n+(p.val-1)*n = p.val*n := by
    rw [Nat.sub_mul,one_mul,add_comm]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left n p.property.pos)
  funext g
  simp only [Function.comp_apply]
  rw [← mul_apply,← pow_add,h,pow_mul,shift_order,one_pow]
  rfl

omit [E.IsElliptic] in
lemma power_rho (n : ℕ) (g : G) (x : L) : J g ((S ^ n) x) = (S ^ n) (J g x) := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ',mul_apply,mul_apply,shift_rho,ih]

def NormalTest (z : G → L) : Prop :=
  ∀ w, Kummer E p q m χ w → Coboundary p q (fun g h => (B (z g) (J g (w h))).toMul)

lemma test_iff_normal (z : G → L) : Test E p q m χ z ↔ NormalTest E p q m χ z := by
  constructor
  · intro h w hw
    have t := h _ (kummer_shift E p q m χ (halfStep p.val m) hw)
    unfold orthogonal at t
    simp only [Function.comp_apply,power_rho] at t
    exact t
  · intro h w hw
    obtain ⟨v,hv,rfl⟩ := pre_shift E p q m χ (halfStep p.val m) hw
    unfold orthogonal
    simp only [Function.comp_apply,power_rho]
    exact h v hv

include lc hp in
theorem self_annihilator (hm : m ≠ 0) (z : G → L) (hz : Regular E p q m χ z) :
    Kummer E p q m χ z ↔ NormalTest E p q m χ z :=
  (self_test E p q m χ lc hp hm _ hz).trans (test_iff_normal E p q m χ z)

include lc hp in
theorem root_annihilator (hm : m ≠ 0) (z : G → L) (hz : Regular E p q m χ z) :
    Kummer E p q m χ z ↔
      ∀ w, Kummer E p q m χ w →
        ∃ c : G → Kˣ, IsLocallyConstant c ∧ (∀ g, c g ^ N = 1) ∧
        ∀ g h, c g * (atPrime p q).act g (c h) / c (g*h) =
          (B (z g) (J g (w h))).toMul := by
  rw [self_annihilator E p q m χ lc hp hm _ hz]
  constructor
  · exact fun h w hw => descend p q (NeZero.ne N) (h w hw) (fun _ _ => power_one E p q m _ _)
  · intro h w hw
    obtain ⟨c,c1,_,c2⟩ := h w hw
    exact ⟨c,c1,c2⟩

end Twist.Higher
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.Higher.self_test
#print axioms ECPoints.PadicChart.Twist.Higher.self_annihilator
#print axioms ECPoints.PadicChart.Twist.Higher.root_annihilator
