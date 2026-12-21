import Bridge.NorthCharacters
import Bridge.NorthQuiet

/-!
# Markings and the action on rational radicals

At a marked prime q the arithmetic Frobenius multiplier on any p-th
root of v agrees with the exponent of the conductor-q character at v.
The formula also records the single change of orientation under
conjugation, simultaneously for all v away from the marked prime.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate
namespace Mark
variable {p q v : Nat.Primes} (hpq : p.val ∣ q.val - 1)

def radical (p v : Nat.Primes) := Record.Mode.root p 1 v

lemma radical_pow (p v : Nat.Primes) : radical p v ^ p.val = (v.val : North.QB) := by
  simpa only [radical,pow_one] using Record.Mode.root_pow p 1 v

variable {x : North.QB} (hx : x ^ p.val = (v.val : North.QB))

include hx in
lemma radical_ne : x ≠ 0 := by
  intro h
  rw [h,zero_pow p.property.ne_zero] at hx
  exact Nat.cast_ne_zero.mpr v.property.ne_zero hx.symm

include hx in
lemma scalar (g : North.GQ) :
    ∃ t : ZMod p, g x = North.zeta p.val ^ t.val * x := by
  have h : (g x / x) ^ p.val = 1 := by
    rw [div_pow,← map_pow,hx,map_natCast,div_self (Nat.cast_ne_zero.mpr v.property.ne_zero)]
  have hz := North.primitive_zeta p.property.ne_zero
  obtain ⟨n,_,hn⟩ := hz.eq_pow_of_pow_eq_one h
  exact ⟨n,(div_eq_iff (radical_ne hx)).mp
    ((North.root_nat hz.pow_eq_one n).trans hn).symm⟩

include hx in
lemma reduced_radical (q : Nat.Primes) :
    North.small q (North.via q x) ^ p.val = (v.val : North.kL q) := by
  rw [← North.small_pow,← map_pow,hx,map_natCast,North.small_natCast]

include hx in
lemma reduced_ne (hv : v ≠ q) : North.small q (North.via q x) ≠ 0 := by
  intro h
  have e := reduced_radical hx q
  rw [h,zero_pow p.property.ne_zero] at e
  have hvq : (v.val : ZMod q) = 0 :=
    (algebraMap (ZMod q) (North.kL q)).injective (by rw [map_natCast,map_zero]; exact e.symm)
  exact hv (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property v.property).mp
    ((ZMod.natCast_eq_zero_iff _ _).mp hvq)).symm)

include hpq hx in
theorem frob_on_root (hv : v ≠ q) :
    Frob q x = North.zeta p.val ^ (north hpq (Frob v)).toAdd.val * x := by
  obtain ⟨t,ht⟩ := scalar hx (Frob q)
  have hn := reduced_ne hx hv
  have hz := (North.via_primitive q p.property.ne_zero).pow_eq_one
  have hbound : ‖North.via q (North.zeta p.val ^ t.val)‖ ≤ 1 := by
    rw [map_pow,norm_pow,North.norm_of_root q p.property.ne_zero hz,one_pow]
  have e := congrArg (fun a => North.small q (North.via q a)) ht
  rw [Frob,North.via_loc,North.small_frob,map_mul,
    North.small_mul q hbound ((North.small_ne_zero q).mp hn).le,
    map_pow,North.small_pow] at e
  have eq : t = (north hpq (Frob v)).toAdd := by
    apply North.root_injective (primitive hpq)
    dsimp only
    rw [frobenius hpq hv,← reduced_radical hx q,← pow_mul,mul_comm p.val,size hpq]
    apply mul_right_cancel₀ hn
    rw [← pow_succ,Nat.sub_add_cancel q.property.pos]
    exact e.symm
  rwa [← eq]

theorem frob_radical (hv : v ≠ q) :
    Frob q (radical p v) =
      North.zeta p.val ^ (north hpq (Frob v)).toAdd.val * radical p v :=
  frob_on_root hpq (radical_pow p v) hv

theorem conjugate {g a : North.GQ} (hv : v ≠ q)
    (e : (a⁻¹ * Frob q * a) (radical p v) = g (radical p v))
    (t : ZMod p) (ht : g (radical p v) = North.zeta p.val ^ t.val * radical p v) :
    (north hpq (Frob v)).toAdd = (North.cycl₁ p a).val * t := by
  have hx : a (radical p v) ^ p.val = (v.val : North.QB) := by
    rw [← map_pow,radical_pow,map_natCast]
  have h := congrArg a (e.trans ht)
  rw [← AlgEquiv.mul_apply,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,AlgEquiv.mul_apply,
    frob_on_root hpq hx hv,map_mul,map_pow,North.cycl₁_pow p a
      (North.primitive_zeta p.property.ne_zero).pow_eq_one] at h
  apply North.root_injective (North.primitive_zeta p.property.ne_zero)
  dsimp only
  rw [North.root_mul (North.primitive_zeta p.property.ne_zero).pow_eq_one]
  exact mul_right_cancel₀ (radical_ne hx) h

theorem conjugate_zero {g a : North.GQ} (hv : v ≠ q)
    (e : (a⁻¹ * Frob q * a) (radical p v) = g (radical p v))
    (fixes : g (radical p v) = radical p v) :
    (north hpq (Frob v)).toAdd = 0 := by
  rw [conjugate hpq hv e 0 (by rw [ZMod.val_zero,pow_zero,one_mul,fixes]),mul_zero]

theorem replacement {w : Nat.Primes} (hpw : p.val ∣ w.val - 1)
    (b : (ZMod p)ˣ) (hv : v ≠ q) (hv' : v ≠ w)
    {a : North.GQ} (e : (a⁻¹ * Frob w * a) (radical p v) = Frob q (radical p v))
    (j : North.GLoc v) :
    eta hpq b (.ofMul (North.loc v j)) =
      eta hpw (b * (North.cycl₁ p a)⁻¹) (.ofMul (North.loc v j)) := by
  apply local_match hpq b hpw _ hv hv' _ j
  rw [conjugate hpw hv' e _ (frob_radical hpq hv),Units.val_mul,
    ← mul_assoc, mul_assoc b.val,← Units.val_mul,inv_mul_cancel,Units.val_one,mul_one]

theorem fixed_after_p {g : North.GQ} (hg : North.cycl₁ p g = 1) (v : Nat.Primes) :
    (g ^ p.val) (radical p v) = radical p v := by
  have hz := (North.primitive_zeta p.property.ne_zero).pow_eq_one
  have he : g (North.zeta p.val) = North.zeta p.val := by
    rw [North.cycl₁_pow p g hz,hg,Units.val_one,North.root_one hz]
  obtain ⟨t,ht⟩ := scalar (radical_pow p v) g
  have induct (n : ℕ) : (g ^ n) (radical p v) =
      (North.zeta p.val ^ t.val) ^ n * radical p v := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_mul]; rfl
    | succ n ih =>
      rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,map_pow,map_pow,he,ht,← mul_assoc,← pow_succ]
  rw [induct,pow_right_comm,hz,one_pow,one_mul]

end Mark
end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.Mark.frob_on_root
#print axioms ECPoints.Global.NorthBridge.Mark.replacement
#print axioms ECPoints.Global.NorthBridge.Mark.fixed_after_p
