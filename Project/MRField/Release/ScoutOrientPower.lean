import MRField.Release.ScoutOrientGeo

/-!
# Undo a unit power, invert for arithmetic Frobenius and drop to p

The only order hypothesis at the marked place is on the restriction
of the original Hecke character to the local units.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 6800
namespace MRScout.Orient
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CFT
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.LocalCyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Function Filter Topology
open Multiplicative
open scoped Classical
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] {p ℓ : ℕ}
    [Fact p.Prime] [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "G" => localGal K ι
local notation "π" => resK K ι
local notation "R" => resCard K ι
local notation "Q" => Qpbar ℓ
local notation "V" => finPlace K ι
local notation "χ" => MonoidHom.comp (tateLine K p) (resK K ι)
local notation "C" => completionConditions (K := K) (p := p) ι
variable {n j : ℕ} [NeZero n]

theorem unrotate {A : Type*} [Monoid A] (b : (ZMod n)ˣ) {x : A} (h : x^n = 1) :
    (x^b.val.val)^(b⁻¹).val.val = x := by
  rw [← pow_mul]
  apply Eq.trans _ (pow_one x)
  apply pow_eq_pow_of_modEq _ h
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val,Nat.cast_one]
  exact Units.mul_inv b

def units (v : FinPlace K) (ψ : Hecke K) : CFT.Char v.place.subgroup :=
  (ψ.component v.place).comp v.place.subgroup.subtype continuous_subtype_val

def normal (p : ℕ) (b : (ZMod n)ˣ) (ψ : Hecke K) : Hecke K :=
  ((ψ ^ (b⁻¹).val.val)⁻¹) ^ (n / p)

variable (b : (ZMod n)ˣ) {ψ : Hecke K}

theorem restore (p : ℕ) (h : ψ^n = 1) : (normal p b ψ) ^ b.val.val = (ψ ^ (n/p))⁻¹ := by
  have r := unrotate b⁻¹ h
  rw [inv_inv] at r
  rw [normal,← pow_mul,Nat.mul_comm,pow_mul,inv_pow,r,inv_pow]

omit [Fact p.Prime] [NeZero n] in
theorem killed (hp : p ∣ n) (h : ψ^n = 1) : (normal p b ψ) ^ p = 1 := by
  rw [normal,← pow_mul,Nat.div_mul_cancel hp,inv_pow,← pow_mul,Nat.mul_comm,pow_mul,h,one_pow,inv_one]

omit [Fact p.Prime] [NeZero n] in
theorem away {v : FinPlace K} (h : ψ.Unramified v) : (normal p b ψ).Unramified v :=
  (Hecke.unramified_inv.mpr (h.pow _)).pow _

theorem active (hp : p ∣ n) (h : ψ^n = 1) (ho : orderOf (units V ψ) = n) :
    ¬ (normal p b ψ).Unramified V := by
  intro h₀
  have q := h₀.pow b.val.val
  rw [restore b _ h,Hecke.unramified_inv] at q
  have eq : (units V ψ)^(n/p) = 1 := by
    apply CFT.Char.ext
    intro x
    rw [CFT.Char.pow_apply,CFT.Char.one_apply]
    have t := q x.val x.property
    rw [Hecke.component_pow,CFT.Char.pow_apply] at t
    exact t
  have d := orderOf_dvd_iff_pow_eq_one.mpr eq
  rw [ho] at d
  have pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_neZero n) hp) (Fact.out : p.Prime).pos
  exact (Nat.not_le_of_gt (Nat.div_lt_self (Nat.pos_of_neZero n)
    (Fact.out : p.Prime).one_lt)) (Nat.le_of_dvd pos d)

end MRScout.Orient
#print axioms MRScout.Orient.unrotate
#print axioms MRScout.Orient.restore
#print axioms MRScout.Orient.active
