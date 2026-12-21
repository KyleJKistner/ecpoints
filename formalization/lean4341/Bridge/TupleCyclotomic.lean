import Bridge.TupleFrame
import Selmer.CycloScalar
import Selmer.FramePair

/-!
# The cochain differential with the true local cyclotomic multiplier

The action on every geometric character of the cyclotomic quotient is
the p-adic cyclotomic character reduced to the same finite ring. Transfer
the simultaneous primitive along any generating character.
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

lemma ring_kill : (↑(p.val^m : ℕ) : S) = 0 := by
  rw [Nat.cast_pow]
  exact (C.p_power_zero_iff p.property m m).mpr
    (Nat.le_mul_of_pos_left m (Nat.sub_pos_of_lt p.property.one_lt))

def reduceInt : ZMod (p.val^m) →+* S :=
  Cyclo.castMod (pow_pos p.property.pos _) (ring_kill p m C)

def omega : G →* ZMod (p.val^m) :=
  (PadicInt.toZModPow m).toMonoidHom.comp ((Units.coeHom _).comp
    ((ECPoints.Local.FieldBase.cyc p.val q.val).comp (atPrime p q).σ))

def twistMultiplier : G →* S :=
  (reduceInt p m C).toMonoidHom.comp (omega p q m)

local notation "ψ" => twistMultiplier p q m C

lemma multiplier_lc : IsLocallyConstant (ψ) := by
  have hc : IsLocallyConstant (omega p q m) :=
    (IsLocallyConstant.iff_continuous _).mpr
      ((PadicInt.continuous_toZModPow m).comp (Units.continuous_val.comp
        ((show Continuous (ECPoints.Local.FieldBase.cyc p.val q.val) from
          cyclotomicCharacter.continuous ..).comp (atPrime p q).op.continuous)))
  exact hc.comp (reduceInt p m C)

lemma multiplier_val (g : G) : ψ g = ↑(omega p q m g).val := by
  change reduceInt p m C (omega p q m g) = _
  rw [← map_natCast (reduceInt p m C),ZMod.natCast_zmod_val]

lemma action_unit (g : G) (u : Kˣ) (hu : u ^ (p.val^m) = 1) :
    (atPrime p q).act g u = u ^ (omega p q m g).val := by
  apply Units.ext
  rw [Base.act_val,Units.val_pow_eq_pow_val]
  exact cyclotomicCharacter.spec p.val (MulSemiringAction.toRingAut _ _ ((atPrime p q).σ g))
    _ (show (u : K) ^ p.val ^ m = 1 by rw [← Units.val_pow_eq_pow_val,hu]; rfl)

lemma action_character (g : G) (f : Dμ) (s : S) :
    Characters.action p q g (f s) = f (ψ g * s) := by
  have hf : (f s).toMul ^ (p.val^m) = 1 := by
    change ((p.val^m : ℕ) • f s).toMul = 1
    rw [← map_nsmul,nsmul_eq_mul,ring_kill,zero_mul,map_zero]
    rfl
  rw [multiplier_val,← nsmul_eq_mul,map_nsmul]
  exact congrArg Additive.ofMul (action_unit p q m g (f s).toMul hf)

lemma translate_action (g : G) (f : Dμ) (s : S) :
    (Characters.action p q g).comp (τ f s) = τ f (ψ g * s) := by
  apply AddMonoidHom.ext
  intro t
  rw [AddMonoidHom.comp_apply,Coeff.translate_apply,action_character,Coeff.translate_apply]
  congr 1
  ring

lemma translate_d1 (f : Dμ) (a : G → S) (g h : G) :
    Characters.d1 p q ((τ f) ∘ a) g h = τ f (s1 ψ a g h) := by
  unfold Characters.d1 s1
  simp only [Function.comp_apply,translate_action,map_add,map_sub]
  have aux {Z : Type} [AddCommGroup Z] (x y z : Z) : x+y-z = y-z+x := by
    rw [add_sub_assoc,add_comm]
  exact aux (τ f (a g)) (τ f (ψ g * a h)) (τ f (a (g*h)))

lemma transfer_iff (f : Dμ) (hf : Function.Bijective (τ f)) (v : G → G → S) :
    (∃ c : G → (Dμ), IsLocallyConstant c ∧
      Characters.d1 p q c = fun g h => τ f (v g h)) ↔
      ∃ a : G → S, IsLocallyConstant a ∧ s1 ψ a = v := by
  constructor
  · rintro ⟨c,hc,he⟩
    let d := AddEquiv.ofBijective (τ f) hf
    let a : G → S := d.symm ∘ c
    have h : τ f ∘ a = c := funext fun g => d.apply_symm_apply (c g)
    refine ⟨a,hc.comp d.symm,?_⟩
    funext g l
    apply hf.1
    rw [← translate_d1,h,he]
  · rintro ⟨a,ha,rfl⟩
    exact ⟨τ f ∘ a,ha.comp (τ f),funext fun g => funext (translate_d1 p q m C f a g)⟩

end Twist.Higher
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.Higher.multiplier_lc
#print axioms ECPoints.PadicChart.Twist.Higher.transfer_iff
