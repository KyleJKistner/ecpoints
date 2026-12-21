import Bridge.TupleTranslate
import Selmer.FramePair

/-!
# Two archived columns and the exact archived skew form

The integral-order column map gives a cyclotomic frame as soon as the
underlying Weil pairing is primitive. In this frame all evaluations of
the character-valued pairing are translates of one generating character,
with multiplier exactly Selmer.SwitchRing.Frame.form.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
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
variable {O : Type} [CommRing O] [StarRing O]
  (C : Cyclo.Data O (ZMod p.val) p.val)
local notation "S" => Cyclo.Data.R C m
local notation "σ" => Coeff.action C m A
local notation "Dμ" => S →+ Additive Kˣ

local notation "P" => characterPair E p q m C
local notation "T" => tor A (p.val^m)
local notation "V" => Two → S
local notation "Φ" => Selmer.SwitchRing.Frame.form S
local notation "τ" => Coeff.translate

omit [E.IsElliptic] in
def frameMap (x y : T) : (V) →+ L :=
  AddMonoidHom.mk' (fun u => σ (u 0) (column x) + σ (u 1) (column y))
    (fun u v => by
      simp only [Pi.add_apply,map_add]
      exact add_add_add_comm _ _ _ _)

omit [E.IsElliptic] in
lemma frame_apply (x y : T) (u : V) :
    frameMap E p q m C x y u = σ (u 0) (column x) + σ (u 1) (column y) := rfl

omit [E.IsElliptic] in
lemma frame_scalar (x y : T) (u : V) (s : S) :
    frameMap E p q m C x y (s • u) = σ s (frameMap E p q m C x y u) := by
  simp only [frame_apply,Pi.smul_apply,smul_eq_mul,map_mul,mul_apply,map_add]

theorem frame_pair (x y : T) (u v : V) :
    P (frameMap E p q m C x y u) (frameMap E p q m C x y v) =
      τ (P (column x) (column y)) ((Φ).pair u v) := by
  apply AddMonoidHom.ext
  intro t
  rw [frame_apply,frame_apply,left_add,right_add,right_add]
  simp only [AddMonoidHom.add_apply,sesquilinear,column_self,AddMonoidHom.zero_apply]
  rw [column_swap E p q m C x y,AddMonoidHom.neg_apply,Coeff.translate_apply]
  change 0 + P (column x) (column y) (t * (u 0 * star (v 1))) +
      (-P (column x) (column y) (t * (u 1 * star (v 0))) + 0) =
    P (column x) (column y) (t * (u 0 * star (v 1) - u 1 * star (v 0)))
  rw [zero_add,add_zero,mul_sub,map_sub,sub_eq_add_neg]

theorem generating (hm : m ≠ 0) (x y : T)
    (hxy : IsPrimitiveRoot (symbol E (p.val^m) jQ x y).toMul (p.val^m)) :
    Function.Bijective (τ (P (column x) (column y))) := by
  cases m with
  | zero => exact (hm rfl).elim
  | succ n => exact Coeff.translate_bijective C n _ (socle_nonzero E p q n C x y hxy)

omit [E.IsElliptic] in
lemma separates (u v : V) (huv : ∀ w, (Φ).pair u w = (Φ).pair v w) : u = v := by
  have h1 : star (1 : S) = 1 := map_one (C.conjugation m)
  have hx := huv (Pi.single 1 1)
  have hy := huv (Pi.single 0 1)
  simp [Selmer.SwitchRing.Frame.form,h1] at hx hy
  funext i
  fin_cases i
  · exact hx
  · exact hy

theorem columns_bijective (hm : m ≠ 0) (x y : T)
    (hxy : IsPrimitiveRoot (symbol E (p.val^m) jQ x y).toMul (p.val^m)) :
    Function.Bijective (frameMap E p q m C x y) := by
  let := finite E p q m
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · intro u v h
    apply separates p m C
    intro w
    apply (generating E p q m C hm x y hxy).1
    rw [← frame_pair,← frame_pair,h]
  · rw [Nat.card_fun,C.card,Nat.card_zmod,card E p q m,← pow_mul]
    rw [show Nat.card Two = 2 from Nat.card_fin 2,mul_comm]

def columns (hm : m ≠ 0) (x y : T)
    (hxy : IsPrimitiveRoot (symbol E (p.val^m) jQ x y).toMul (p.val^m)) :
    (V) ≃+ L :=
  AddEquiv.ofBijective (frameMap E p q m C x y) (columns_bijective E p q m C hm x y hxy)

end Twist.Higher
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.Higher.frame_pair
#print axioms ECPoints.PadicChart.Twist.Higher.columns_bijective
