import Bridge.PowerReplacementMark

/-!
# One orientation for all Frobenius coordinates

A single unit at the auxiliary prime recovers all prescribed labels,
including a label at the coefficient prime.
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

section General
variable {q : Nat.Primes} {m : ℕ} [NeZero m] (split : m ∣ q.val - 1) (b : (ZMod m)ˣ)

def oriented : GQ →* Multiplicative (ZMod m) := character split ^ b.val.val

theorem oriented_lc : IsLocallyConstant (oriented split b) :=
  (continuous_character split).comp (fun z => z ^ b.val.val)

theorem oriented_value (g : GQ) :
    (oriented split b g).toAdd = b.val * (character split g).toAdd := by
  rw [oriented,MonoidHom.pow_apply,toAdd_pow,nsmul_eq_mul,ZMod.natCast_zmod_val]

theorem oriented_away : Unramified {q} (oriented split b) := by
  intro v hv i hi
  rw [oriented,MonoidHom.pow_apply,away split hv _ hi,one_pow]

theorem oriented_full (x : Multiplicative (ZMod m)) :
    ∃ i ∈ inertia q, oriented split b (North.loc q i) = x := by
  let t := (b⁻¹).val * x.toAdd
  refine ⟨tau q ^ t.val,(inertia q).pow_mem (tau_mem q) _,Multiplicative.toAdd.injective ?_⟩
  rw [oriented_value,map_pow,map_pow,toAdd_pow,tame_value,nsmul_eq_mul,mul_one,
    ZMod.natCast_zmod_val,show t = _ from rfl,← mul_assoc,← Units.val_mul,
    mul_inv_cancel,Units.val_one,one_mul]

end General

variable {q v : Nat.Primes} (p : Nat.Primes) (d : ℕ)
local notation "M" => p.val ^ (d+1)
local notation "C" => Multiplicative (ZMod (M))
variable (split : p.val ^ (d+1) ∣ q.val - 1) (a : North.GQ)

theorem conjugate {x : QB} (hx : x ^ (M) = (v.val : QB)) (hv : v ≠ q)
    (t : (C)) (e : (a⁻¹ * Frob q * a) x = North.zeta (M) ^ t.toAdd.val * x) :
    oriented split (level p d a)⁻¹ (Frob v) = t := by
  have hy : a x ^ (M) = (v.val : QB) := by rw [← map_pow,hx,map_natCast]
  have h := congrArg a e
  rw [← AlgEquiv.mul_apply,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,
    AlgEquiv.mul_apply,root_frob split hy hv,map_mul,map_pow,
    North.cycl_pow p a (North.primitive_zeta (NeZero.ne (M))).pow_eq_one] at h
  have ht : (character split (Frob v)).toAdd = (level p d a).val * t.toAdd := by
    apply root_injective (North.primitive_zeta (NeZero.ne (M)))
    dsimp only
    rw [root_mul (North.primitive_zeta (NeZero.ne (M))).pow_eq_one]
    exact mul_right_cancel₀ (nonzero hy) h
  apply Multiplicative.toAdd.injective
  rw [oriented_value,ht,← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]

theorem level_frob (hne : q ≠ p) :
    level p d (Frob q) = 1 ↔ (M) ∣ q.val-1 := by
  have e : (level p d (Frob q)).val = (q.val : ZMod (M)) :=
    (absolute_modCyc_pow p _ (d+1)).symm.trans
      (residue_frob _ q (fun h => hne (Subtype.ext
        ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp (q.property.dvd_of_dvd_pow h)))))
  rw [← Units.val_inj,Units.val_one,e,← Nat.modEq_iff_dvd' q.property.pos,
    ← ZMod.natCast_eq_natCast_iff,Nat.cast_one,eq_comm]

end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.oriented_away
#print axioms ECPoints.PowerLocal.Replacement.oriented_full
#print axioms ECPoints.PowerLocal.Replacement.conjugate
#print axioms ECPoints.PowerLocal.Replacement.level_frob
