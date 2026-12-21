import Bridge.NorthKummerMarks
import Bridge.RadicalVector

/-!
# Prime-conductor markings of arbitrary order dividing q−1

This extends the prime-valued Mark.frob_on_root to arbitrary order m
using the same normalization at the chosen tame generator. Twisting by
a unit then compensates for the common Frobenius conjugation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 180000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge

open OAI.NumberTheory.Transcendence.Arith.Local (modCyc_inertia)
variable {q v : Nat.Primes} {m : ℕ} (split : m ∣ q.val - 1)

def size (q : Nat.Primes) (m : ℕ) := (q.val-1)/m
def reduced (q : Nat.Primes) (m : ℕ) := small q (via q (North.zeta m))

include split in
theorem size_mul : size q m * m = q.val - 1 := Nat.div_mul_cancel split

include split in
theorem primitive : IsPrimitiveRoot (reduced q m) m :=
  primitive_small_zeta (fun e => (not_le.mpr (Nat.sub_lt q.property.pos one_pos))
    (Nat.le_of_dvd (Nat.sub_pos_of_lt q.property.one_lt) (e.trans split)))

variable [NeZero m]

include split in
theorem values (g : North.GQ) :
    ∃ b : ZMod m, reduced q m ^ b.val =
      (algebraMap (ZMod q) (kL q) (cycl₁ q g).val) ^ size q m := by
  have e : ((algebraMap (ZMod q) (kL q) (cycl₁ q g).val) ^ size q m) ^ m = 1 := by
    rw [← pow_mul,size_mul split,← map_pow,ZMod.pow_card_sub_one_eq_one (cycl₁ q g).ne_zero,map_one]
  obtain ⟨i,hi,eq⟩ := (primitive split).eq_pow_of_pow_eq_one e
  exact ⟨i,by rw [ZMod.val_natCast_of_lt hi,eq]⟩

/-- The unscaled marking, uniquely specified by its power-residue identity. -/
def character : GQ →* Multiplicative (ZMod m) where
  toFun g := Multiplicative.ofAdd (values split g).choose
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply root_injective (primitive split)
    change reduced q m ^ (values split 1).choose.val = reduced q m ^ (0 : ZMod m).val
    rw [(values split 1).choose_spec,map_one,Units.val_one,map_one,one_pow,ZMod.val_zero,pow_zero]
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    apply root_injective (primitive split)
    change reduced q m ^ (values split (g*h)).choose.val =
      reduced q m ^ ((values split g).choose + (values split h).choose).val
    rw [(values split (g*h)).choose_spec,root_add (primitive split).pow_eq_one,
      (values split g).choose_spec,(values split h).choose_spec,map_mul,Units.val_mul,
      map_mul,mul_pow]

theorem character_spec (g : GQ) :
    reduced q m ^ (character split g).toAdd.val =
      (algebraMap (ZMod q) (kL q) (cycl₁ q g).val) ^ size q m :=
  (values split g).choose_spec

theorem agrees {g h : GQ} (e : cycl₁ q g = cycl₁ q h) :
    character split g = character split h := by
  apply Multiplicative.toAdd.injective
  apply root_injective (primitive split)
  dsimp only
  rw [character_spec,character_spec,e]

theorem continuous_character : IsLocallyConstant (character split) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
  apply ((IsLocallyConstant.iff_eventually_eq _).mp (residue_lc q) g).mono
  intro h e
  apply agrees
  rw [← absolute_modCyc,← absolute_modCyc]
  exact e

theorem away (hv : v ≠ q) (i : GLoc v) (hi : i ∈ inertia v) :
    character split (North.loc v i) = 1 := by
  rw [← map_one (character split)]
  apply agrees
  rw [map_one,← absolute_modCyc,absolute_loc]
  rw [local_inertia_eq] at hi
  exact modCyc_inertia (point v) hi (fun h => hv
    (Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.property q.property).mp h)))

theorem tame_value : (character split (North.loc q (tau q))).toAdd = 1 := by
  have hn : size q m ≠ 0 := by
    intro h
    have e := size_mul split
    rw [h,zero_mul] at e
    exact (Nat.sub_pos_of_lt q.property.one_lt).ne e
  apply root_injective (primitive split)
  dsimp only
  rw [character_spec,root_one (primitive split).pow_eq_one,cycl₁_tau,
    ← small_pow,← map_pow,← size_mul split,North.zeta_pow hn]
  rfl

theorem character_frob (hv : v ≠ q) :
    reduced q m ^ (character split (Frob v)).toAdd.val = (v.val : kL q) ^ size q m := by
  rw [character_spec,Frob,cycl₁_frob hv.symm,map_natCast]


variable {x : QB} (hx : x ^ m = (v.val : QB))

include hx in
theorem nonzero : x ≠ 0 := by
  intro h
  rw [h,zero_pow (NeZero.ne m)] at hx
  exact Nat.cast_ne_zero.mpr v.property.ne_zero hx.symm

include hx in
theorem root_frob (hv : v ≠ q) :
    Frob q x = North.zeta m ^ (character split (Frob v)).toAdd.val * x := by
  have hn : (small q (via q x)) ^ m = (v.val : kL q) := by
    rw [← small_pow,← map_pow,hx,map_natCast,small_natCast]
  have hne : small q (via q x) ≠ 0 := by
    intro h
    rw [h,zero_pow (NeZero.ne m)] at hn
    have hvq : (v.val : ZMod q) = 0 :=
      (algebraMap (ZMod q) (kL q)).injective (by rw [map_natCast,map_zero]; exact hn.symm)
    exact hv (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property v.property).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hvq)).symm)
  have hpow : (Frob q x / x) ^ m = 1 := by
    rw [div_pow,← map_pow,hx,map_natCast,div_self (Nat.cast_ne_zero.mpr v.property.ne_zero)]
  obtain ⟨a,ha,he⟩ := (primitive_zeta (NeZero.ne m)).eq_pow_of_pow_eq_one hpow
  have hr : Frob q x = North.zeta m ^ a * x := (div_eq_iff (nonzero hx)).mp he.symm
  have hunit : ‖via q (North.zeta m ^ a)‖ ≤ 1 := by
    rw [map_pow,norm_pow,norm_of_root q (NeZero.ne m)
      (via_primitive q (NeZero.ne m)).pow_eq_one,one_pow]
  have e := congrArg (fun b => small q (via q b)) hr
  rw [Frob,via_loc,small_frob,map_mul,small_mul q hunit ((small_ne_zero q).mp hne).le,
    map_pow,small_pow] at e
  have eu : (a : ZMod m) = (character split (Frob v)).toAdd := by
    apply root_injective (primitive split)
    dsimp only
    rw [ZMod.val_natCast_of_lt ha,character_frob split hv,← hn,← pow_mul,mul_comm m,
      size_mul split]
    apply mul_right_cancel₀ hne
    rw [← pow_succ,Nat.sub_add_cancel q.property.pos]
    exact e.symm
  rw [← eu,ZMod.val_natCast_of_lt ha,hr]

end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.continuous_character
#print axioms ECPoints.PowerLocal.Replacement.away
#print axioms ECPoints.PowerLocal.Replacement.tame_value
#print axioms ECPoints.PowerLocal.Replacement.root_frob
