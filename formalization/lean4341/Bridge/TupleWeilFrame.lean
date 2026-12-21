import Bridge.TupleCyclotomic
import Selmer.FramePair

/-!
# The actual twist representation in the cyclotomic frame

Any primitive pair gives a finite Weil frame. Transport the local action
through it. The resulting linear representation acts on the archived form
by the true cyclotomic multiplier and the character cup is its translate.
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

local notation "ψ" => twistMultiplier p q m C

structure WeilFrame where
  i : (V) ≃+ L
  scalar : ∀ s u, i (s • u) = σ s (i u)
  f : Dμ
  generates : Function.Bijective (τ f)
  pair : ∀ u v, P (i u) (i v) = τ f ((Φ).pair u v)

def weilFrameOf (hm : m ≠ 0) (x y : T)
    (hxy : IsPrimitiveRoot (symbol E (p.val^m) jQ x y).toMul (p.val^m)) :
    WeilFrame E p q m C where
  i := columns E p q m C hm x y hxy
  scalar := fun s u => frame_scalar E p q m C x y u s
  f := P (column x) (column y)
  generates := generating E p q m C hm x y hxy
  pair := frame_pair E p q m C x y

theorem weilFrame_exists (hm : m ≠ 0) : Nonempty (WeilFrame E p q m C) := by
  obtain ⟨x,y,h⟩ := primitive_pair E p q m
  exact ⟨weilFrameOf E p q m C hm x y h⟩

namespace WeilFrame
variable {E p q m C} (F : WeilFrame E p q m C)
def linear (g : G) : Module.End S (V) where
  toFun x := F.i.symm (J g (F.i x))
  map_add' x y := by rw [map_add,map_add,map_add]
  map_smul' s x := by
    apply F.i.injective
    rw [F.i.apply_symm_apply,F.scalar,scalar_act,F.scalar,F.i.apply_symm_apply]
    rfl

def rep : Representation S G (V) where
  toFun := F.linear χ
  map_one' := by
    apply LinearMap.ext
    intro u
    change F.i.symm (J 1 (F.i u)) = u
    rw [map_one]
    exact F.i.symm_apply_apply _
  map_mul' g h := by
    apply LinearMap.ext
    intro u
    change F.i.symm (J (g*h) (F.i u)) =
      F.i.symm (J g (F.i (F.i.symm (J h (F.i u)))))
    rw [F.i.apply_symm_apply,map_mul]
    rfl

lemma rep_apply (g : G) (x : V) : F.i (F.rep χ g x) = J g (F.i x) :=
  F.i.apply_symm_apply _

lemma sim (g : G) (x y : V) :
    (Φ).pair (F.rep χ g x) (F.rep χ g y) = ψ g * (Φ).pair x y := by
  apply F.generates.1
  rw [← F.pair,F.rep_apply,F.rep_apply,← translate_action]
  apply AddMonoidHom.ext
  intro s
  rw [character_act,F.pair,AddMonoidHom.comp_apply]

lemma rep_lc (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) : LC₁ (𝓝) (F.rep χ) := by
  intro g
  have he : ∀ᶠ h in 𝓝 g, ∀ u : V, J h (F.i u) = J g (F.i u) :=
    eventually_all.mpr fun u => rho_orbit E p q m χ lc (F.i u) g
  filter_upwards [he] with h hh
  apply LinearMap.ext
  intro u
  apply F.i.injective
  rw [F.rep_apply,F.rep_apply,hh]

lemma cup (z w : G → (V)) (g h : G) :
    P (F.i (z g)) (J g (F.i (w h))) =
      τ F.f (cup11 Φ (F.rep χ) z w g h) := by
  rw [← F.rep_apply,F.pair]
  rfl

theorem cup_transfer (z w : G → (V)) :
    (∃ c : G → (Dμ), IsLocallyConstant c ∧
      Characters.d1 p q c = fun g h => P (F.i (z g)) (J g (F.i (w h)))) ↔
      ∃ a : G → S, IsLocallyConstant a ∧ s1 ψ a = cup11 Φ (F.rep χ) z w := by
  simp only [F.cup]
  exact transfer_iff p q m C F.f F.generates _

end WeilFrame
end Twist.Higher
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.Higher.weilFrame_exists
#print axioms ECPoints.PadicChart.Twist.Higher.WeilFrame.sim
#print axioms ECPoints.PadicChart.Twist.Higher.WeilFrame.rep_lc
#print axioms ECPoints.PadicChart.Twist.Higher.WeilFrame.cup_transfer
