import MRField.Release.QACornerResidue
import MRField.Generator
import MRField.Tower
import OAI.NumberTheory.Transcendence.Shared.ModCyc

/-!
# Common change of scalar for a sampled coordinate

The generator used for the integral interpolation need not be
the distinguished Tate root. Both choices of twist are covered.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace QACorner
open MRField MRField.Orbit Finset
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith.CFT
variable {p t : ℕ} [hp : Fact p.Prime]

def coordinate (x : Indices p t) (d : ZMod p) :=
  ∃ j : ℕ, generator (p^(t+1)) ^ j = x ∧ d = (j : ZMod p)

theorem coordinate_sum (x : Indices p t) (j : ℕ) (e : generator (p^(t+1)) ^ j = x) :
    coordinate x (residue p t (∑ i ∈ range j, Coeff.z p t ^ i)) :=
  ⟨j,e,residue_sum j⟩

def asRoot (x : Indices p t) : qbar := x.val

theorem calibrate (p t : ℕ) [hp : Fact p.Prime] :
    ∃ c : ZMod p, c ≠ 0 ∧ ∀ x : Indices p t, ∀ d, coordinate x d →
      tateChar p (c*d) = (asRoot x) ^ (p^t) := by
  let z : Indices p t := generator _
  have val (i : ℕ) : asRoot (z^i) = asRoot z ^ i := by
    simp only [asRoot,Subgroup.coe_pow,Units.val_pow_eq_pow_val]
  have exponent : (asRoot z ^ (p^t)) ^ p = 1 := by
    rw [← pow_mul,← pow_succ,← val,show p^(t+1) = orderOf z from (generator_order _).symm,
      pow_orderOf_eq_one]
    rfl
  obtain ⟨c,hc⟩ := exists_tateChar exponent
  refine ⟨c,?_,?_⟩
  · intro e
    rw [e,AddChar.map_zero_eq_one,← val] at hc
    have bad : z ^ (p^t) = 1 := Subtype.ext (Units.ext hc.symm)
    have h : p^(t+1) ≤ p^t := (generator_order _).symm.trans_le
      (Nat.le_of_dvd (pow_pos hp.out.pos t) (orderOf_dvd_of_pow_eq_one bad))
    exact (pow_lt_pow_right₀ hp.out.one_lt (Nat.lt_succ_self t)).not_ge h
  rintro _ _ ⟨j,rfl,rfl⟩
  change tateChar p (c * j) = asRoot (z^j) ^ (p^t)
  rw [mul_comm,← nsmul_eq_mul,AddChar.map_nsmul_eq_pow,hc,val,← pow_mul,← pow_mul,
    Nat.mul_comm]

variable {G : Type}

def Signed (x : G → Indices p t) (a : G → ZMod p) : Prop :=
  (∀ g, asRoot (x g) ^ (p^t) = tateChar p (a g)) ∨
  (∀ g, asRoot (x g) ^ (p^t) = (tateChar p (a g))⁻¹)

theorem signed_scale {x : G → Indices p t} {d a : G → ZMod p}
    (e : ∀ g, coordinate (x g) (d g)) (s : Signed x a) :
    ∃ u : ZMod p, u ≠ 0 ∧ ∀ g, d g = u * a g := by
  obtain ⟨c,hc,converted⟩ := calibrate p t
  rcases s with h | h
  · refine ⟨c⁻¹,inv_ne_zero hc,fun g => ?_⟩
    have b := injective_tateChar p ((converted _ _ (e g)).trans (h g))
    rw [← b,inv_mul_cancel_left₀ hc]
  refine ⟨-c⁻¹,neg_ne_zero.mpr (inv_ne_zero hc),fun g => ?_⟩
  have b : c * d g = -a g := by
    apply injective_tateChar p
    rw [converted _ _ (e g),h,← zero_sub,AddChar.map_sub_eq_div,AddChar.map_zero_eq_one,one_div]
  rw [neg_mul,← mul_neg,← b,inv_mul_cancel_left₀ hc]

variable {k : Type} [Field k] {m : ℕ} {a b : Character k}
    (ha : orderOf (submark p (m+1) t a) = p^(t+1))
    (hb : orderOf (submark p (m+1) t b) = p^(t+1))

theorem ratio_power (bound : t ≤ m) (g : SAV.GK k) :
    asRoot (Character.rotation ha g / Character.rotation hb g) ^ (p^t) =
      (a / b) g ^ (p^(m+1) / p) := by
  have size : p^(m+1) / p = p^m := by
    rw [pow_succ,Nat.mul_div_cancel _ hp.out.pos]
  simp only [asRoot,Subgroup.coe_div,Units.val_div_eq_div_val,Character.rotation_val,submark,
    Char.pow_apply,Char.div_apply,← div_pow,← pow_mul,← pow_add,size,
    show m+1-(t+1)+t = m by omega]

end QACorner
#print axioms QACorner.coordinate_sum
#print axioms QACorner.calibrate
#print axioms QACorner.signed_scale
#print axioms QACorner.ratio_power
