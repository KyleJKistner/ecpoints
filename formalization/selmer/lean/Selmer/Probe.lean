import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Group.Nat.Units
import Mathlib.Algebra.Prime.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.RingTheory.Ideal.Basic

/-!
# Detecting one vector by scalar tests

Over ℤ/pᵏ, every nonzero principal ideal contains the same nonzero
element p^(k−1). For a nonzero vector the dot product takes this value,
so a translation identifies its fibre with the zero fibre. Subtracting
the two indicator sums gives integral orthogonality, including when the
index set is empty. On ℕ, `Irreducible p` is the definition of `Nat.Prime p`.
-/

set_option autoImplicit false
namespace Selmer.Probe

variable {B R : Type*} [Fintype B] [CommRing R]

/-- One scalar test with coefficients u. -/
def dot (u v : B → R) : R := ∑ b, u b * v b

@[simp] theorem dot_zero (u : B → R) : dot u 0 = 0 := by simp [dot]

theorem dot_sub (u v w : B → R) : dot u (v - w) = dot u v - dot u w := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem dot_sub_left (u v w : B → R) : dot (u - v) w = dot u w - dot v w := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

variable {p k : ℕ}

/-- The generator of the smallest nonzero ideal for p prime and k positive. -/
def target (p k : ℕ) : ZMod (p ^ k) := ↑(p ^ (k - 1) : ℕ)

private theorem cast_eq_zero_iff {a n : ℕ} (hn : 0 < n) :
    (a : ZMod n) = 0 ↔ n ∣ a := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
    change (a : Fin (n + 1)) = 0 ↔ _
    rw [Fin.ext_iff, Fin.val_natCast, Fin.val_zero, Nat.dvd_iff_mod_eq_zero]

private theorem cast_surjective {n : ℕ} (hn : 0 < n) (x : ZMod n) :
    ∃ a : ℕ, (a : ZMod n) = x := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
    change Fin (n + 1) at x
    refine ⟨x.val, ?_⟩
    change (x.val : Fin (n + 1)) = x
    exact Fin.ext ((Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt x.isLt))

theorem target_ne_zero (hp : Irreducible p) (hk : 0 < k) : target p k ≠ 0 := by
  have h : 1 < p := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hp.ne_zero, hp.ne_one⟩
  have hpos := Nat.lt_trans Nat.zero_lt_one h
  intro he
  have hd := (cast_eq_zero_iff (Nat.pow_pos hpos)).mp he
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right h (Nat.sub_lt hk Nat.zero_lt_one)))
    (Nat.le_of_dvd (Nat.pow_pos hpos) hd)

/-- In pᵏ = d·m with d a proper divisor, m is a nonunit divisor of
pᵏ. Thus p divides m and cancels from both sides. -/
private theorem proper_dvd (hp : Irreducible p) (hk : 0 < k)
    {d : ℕ} (hd : d ∣ p ^ k) (hne : d ≠ p ^ k) : d ∣ p ^ (k - 1) := by
  obtain ⟨m, hm⟩ := hd
  have hm1 : m ≠ 1 := by
    intro h
    exact hne (by rw [hm, h, mul_one])
  have hmp : p ∣ m := by
    obtain ⟨a, ha⟩ := Nat.gcd_dvd_right m p
    rcases hp.isUnit_or_isUnit ha with h | h
    · have hcop : m.Coprime p := Nat.isUnit_iff.mp h
      exact (hm1 ((hcop.pow_right k).eq_one_of_dvd ⟨d, hm.trans (mul_comm d m)⟩)).elim
    · rw [Nat.isUnit_iff.mp h, mul_one] at ha
      exact ha.symm ▸ Nat.gcd_dvd_left m p
  obtain ⟨q, hq⟩ := hmp
  refine ⟨q, Nat.mul_right_cancel (Nat.pos_of_ne_zero hp.ne_zero) ?_⟩
  rw [← pow_succ, Nat.sub_add_cancel hk, hm, hq, mul_assoc, mul_comm q p]

/-- Bézout gives a coefficient carrying a nonzero residue to the target,
even when the residue is a zero divisor. -/
theorem exists_mul_target (hp : Irreducible p) (hk : 0 < k)
    {x : ZMod (p ^ k)} (hx : x ≠ 0) : ∃ c, c * x = target p k := by
  have hn : 0 < p ^ k := Nat.pow_pos (Nat.pos_of_ne_zero hp.ne_zero)
  obtain ⟨a, rfl⟩ := cast_surjective hn x
  have hd : a.gcd (p ^ k) ≠ p ^ k := by
    intro h
    exact hx ((cast_eq_zero_iff hn).mpr (h ▸ Nat.gcd_dvd_left a (p ^ k)))
  obtain ⟨q, hq⟩ := proper_dvd hp hk (Nat.gcd_dvd_right a (p ^ k)) hd
  have hb := congrArg (fun z : ℤ => (z : ZMod (p ^ k))) (Nat.gcd_eq_gcd_ab a (p ^ k))
  have hzero : (↑(p ^ k : ℕ) : ZMod (p ^ k)) = 0 := (cast_eq_zero_iff hn).mpr dvd_rfl
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, hzero, zero_mul, add_zero] at hb
  refine ⟨(↑(a.gcdA (p ^ k)) : ZMod (p ^ k)) * q, ?_⟩
  rw [target, hq, Nat.cast_mul, hb, mul_comm _ (a : ZMod (p ^ k)), mul_assoc]

/-- The same nonzero target belongs to every nonzero ideal. -/
theorem target_mem (hp : Irreducible p) (hk : 0 < k)
    {I : Ideal (ZMod (p ^ k))} (hI : I ≠ ⊥) : target p k ∈ I := by
  obtain ⟨x, hx, hne⟩ := (Submodule.ne_bot_iff I).mp hI
  obtain ⟨c, hc⟩ := exists_mul_target hp hk hne
  exact hc ▸ I.mul_mem_left c hx

theorem exists_dot_target (hp : Irreducible p) (hk : 0 < k)
    {v : B → ZMod (p ^ k)} (hv : v ≠ 0) : ∃ u, dot u v = target p k := by
  classical
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hv
  obtain ⟨c, hc⟩ := exists_mul_target hp hk hb
  refine ⟨Pi.single b c, ?_⟩
  simp [dot, Pi.single_apply, ite_mul, hc]

/-- Translate the fibre of t to the zero fibre. -/
theorem fibre_sum_eq [DecidableEq B] [Fintype R] [DecidableEq R]
    {v w : B → R} {t : R} (hw : dot w v = t) :
    (∑ u, if dot u v = t then (1 : ℤ) else 0) =
      ∑ u, if dot u v = 0 then (1 : ℤ) else 0 := by
  apply Fintype.sum_equiv (Equiv.subRight w)
  intro u
  simp only [Equiv.subRight_apply, dot_sub_left, hw, sub_eq_zero]

/-- Exact orthogonality of the signed scalar tests. -/
theorem orthogonality [DecidableEq B] [NeZero p] (hp : Irreducible p) (hk : 0 < k)
    (v : B → ZMod (p ^ k)) :
    (∑ u, ((if dot u v = 0 then (1 : ℤ) else 0) -
      (if dot u v = target p k then (1 : ℤ) else 0))) =
      if v = 0 then (Fintype.card (B → ZMod (p ^ k)) : ℤ) else 0 := by
  by_cases hv : v = 0
  · subst v
    simp [(target_ne_zero hp hk).symm]
  · obtain ⟨w, hw⟩ := exists_dot_target hp hk hv
    rw [if_neg hv, Finset.sum_sub_distrib, fibre_sum_eq hw, sub_self]

/-- The identity with coefficients in A, for example ℚ for averaging. -/
theorem orthogonality_cast (A : Type*) [AddCommGroupWithOne A]
    [DecidableEq B] [NeZero p] (hp : Irreducible p) (hk : 0 < k)
    (v : B → ZMod (p ^ k)) :
    (∑ u, ((if dot u v = 0 then (1 : A) else 0) -
      (if dot u v = target p k then (1 : A) else 0))) =
      if v = 0 then (Fintype.card (B → ZMod (p ^ k)) : A) else 0 := by
  simpa only [Int.cast_sum, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
    Int.cast_natCast] using congrArg (fun z : ℤ => (z : A)) (orthogonality hp hk v)

end Selmer.Probe

#print axioms Selmer.Probe.target_ne_zero
#print axioms Selmer.Probe.exists_mul_target
#print axioms Selmer.Probe.target_mem
#print axioms Selmer.Probe.exists_dot_target
#print axioms Selmer.Probe.fibre_sum_eq
#print axioms Selmer.Probe.orthogonality
#print axioms Selmer.Probe.orthogonality_cast
