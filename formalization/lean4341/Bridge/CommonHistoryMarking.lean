import Bridge.PowerReplacementProjectedMode
import Bridge.PowerReplacementOrientation

/-!
# Bijection of full cyclotomic orientations with inertia generators
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.Marking
open Finset
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic


open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record

open ECPoints.Global.NorthBridge (Frob)
open ECPoints.PowerLocal.Replacement
open ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Curve
open ECPoints.PowerLocal.Box
open scoped Topology

variable {G : Type} [CommGroup G] [Fintype G] {C : Subgroup G}
    {p : Nat.Primes} {k n : ℕ} {ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))}
    (T : InertiaType ℓ C n k) (hk : k ≤ n)
    {q : Nat.Primes} (div : p.val ^ (n+1) ∣ q.val - 1)

local notation "N" => p.val ^ (n+1)
local notation "M" => p.val ^ (k+1)

theorem compatible (hk : k ≤ n) (g : North.GQ) :
    (((level p n g).val.val : ℕ) : ZMod (M)) = (level p k g).val := by
  let d := pow_dvd_pow p.val (Nat.succ_le_succ hk)
  have h : ZMod.castHom d (ZMod (M)) (level p n g).val = (level p k g).val :=
    PadicInt.cast_toZModPow (k+1) (n+1) (Nat.succ_le_succ hk) (cycl p g).val
  rw [← h,← ZMod.natCast_zmod_val (level p n g).val,map_natCast]
  rw [ZMod.natCast_zmod_val]

omit [Fintype G] in
include T in
theorem mark_power (a : Generator C) (u : (ZMod (N))ˣ) :
    Subgroup.zpowers (a.val ^ u.val.val) = C := by
  have co : u.val.val.Coprime (orderOf a.val) := by
    rw [T.order_eq a]
    exact ZMod.val_coe_unit_coprime u
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime co
  refine le_antisymm (Subgroup.zpowers_le_of_mem (C.pow_mem a.mem _)) ?_
  apply a.property.ge.trans
  apply Subgroup.zpowers_le_of_mem
  have h := (Subgroup.zpowers (a.val ^ u.val.val)).pow_mem (Subgroup.mem_zpowers _) m
  rwa [hm] at h

def mark (T : InertiaType ℓ C n k) (a : Generator C) (u : (ZMod (N))ˣ) : Generator C :=
  ⟨a.val ^ u⁻¹.val.val,mark_power T a _⟩

omit [Fintype G] in
theorem mark_injective (a : Generator C) : Function.Injective (mark T a) := by
  intro u v h
  have e : a.val ^ u⁻¹.val.val = a.val ^ v⁻¹.val.val := congrArg Subtype.val h
  rw [pow_inj_mod,T.order_eq a,Nat.mod_eq_of_lt (ZMod.val_lt u⁻¹.val),
    Nat.mod_eq_of_lt (ZMod.val_lt v⁻¹.val)] at e
  exact inv_injective (Units.ext (ZMod.val_injective _ e))

def identify (a : Generator C) : (ZMod (N))ˣ ≃ Generator C :=
  Equiv.ofBijective (mark T a) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨mark_injective T a,by
      rw [ZMod.card_units_eq_totient,Fintype.card_subtype]
      exact (Pivot.generator_count p n T.order T.cyclic).symm⟩)

#print axioms identify

end ECPoints.Conductor.HaarFinite.Marking
