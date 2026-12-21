import Bridge.PowerSiteArithmetic

/-!
# A generator sum from two tests on one generator

Only the powers of a single element matter. Apply orthogonality to the
cyclic subgroup and its subgroup of index p. No choice of representatives
of units or their lifts enters the answer.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top
open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef
open ECPoints.PowerLocal.Box ECPoints.PowerLocal.Replacement
attribute [local instance] isGalois_fixedField

variable {G : Type} [CommGroup G] [Fintype G] (a : G)

def members (a : G) : Finset G := Finset.univ.filter fun g => g ∈ Subgroup.zpowers a

theorem mem_members (x : G) : x ∈ members a ↔ x ∈ Subgroup.zpowers a := by
  simp only [members,Finset.mem_filter,Finset.mem_univ,true_and]

theorem cyclic_sum (f : G → ℂ) (hf : ∀ m : ℕ, f (a ^ m) = f a ^ m) :
    (∑ g ∈ members a, f g) = if f a = 1 then (orderOf a : ℂ) else 0 := by
  rw [Finset.sum_subtype _ (p := fun g => g ∈ Subgroup.zpowers a) (mem_members a)]
  split_ifs with ha
  · have h : ∀ g : Subgroup.zpowers a, f g.val = 1 := by
      intro g
      obtain ⟨m,hm⟩ := mem_powers_iff_mem_zpowers.mpr g.property
      rw [← show a ^ m = g.val from hm,hf,ha,one_pow]
    simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
      ← Nat.card_eq_fintype_card,Nat.card_zpowers]
  · have h : f a * (∑ g : Subgroup.zpowers a, f g.val) =
          ∑ g : Subgroup.zpowers a, f g.val := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft (⟨a,Subgroup.mem_zpowers a⟩ :
        Subgroup.zpowers a)) _ _ fun g => ?_
      change f a * f g.val = f (a * g.val)
      obtain ⟨m,hm⟩ := mem_powers_iff_mem_zpowers.mpr g.property
      rw [← show a ^ m = g.val from hm,← pow_succ',hf,hf,pow_succ']
    by_contra hn
    exact ha (mul_right_cancel₀ hn (h.trans (one_mul _).symm))

variable (p : Nat.Primes) {n : ℕ} (ha : orderOf a = p.val ^ (n+1))

include ha in
theorem power_order : orderOf (a ^ p.val) = p.val ^ n := by
  rw [orderOf_pow,ha,Nat.gcd_eq_right (dvd_pow_self _ (Nat.succ_ne_zero n)),
    pow_succ,Nat.mul_div_cancel _ p.property.pos]

include ha in
theorem generation :
    (Finset.univ.filter fun g : G => Subgroup.zpowers g = Subgroup.zpowers a) =
      members a \ members (a ^ p.val) := by
  ext g
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,mem_members]
  constructor
  · intro h
    refine ⟨h ▸ Subgroup.mem_zpowers g,fun hg => ?_⟩
    have le := Subgroup.card_le_of_le (Subgroup.zpowers_le_of_mem hg)
    rw [h,Nat.card_zpowers,Nat.card_zpowers,power_order a p ha,ha] at le
    exact (pow_lt_pow_right₀ p.property.one_lt (Nat.lt_succ_self n)).not_ge le
  · rintro ⟨hg,hn⟩
    obtain ⟨k,rfl : a ^ k = g⟩ := mem_powers_iff_mem_zpowers.mpr hg
    have hk : ¬p.val ∣ k := by
      rintro ⟨l,rfl⟩
      rw [pow_mul] at hn
      exact hn ((Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) _)
    have co : k.Coprime (orderOf a) := by
      rw [ha]
      exact p.property.coprime_pow_of_not_dvd hk
    obtain ⟨l,hl⟩ := exists_pow_eq_self_of_coprime co
    refine le_antisymm (Subgroup.zpowers_le_of_mem hg) (Subgroup.zpowers_le_of_mem ?_)
    have hm := (Subgroup.zpowers (a^k)).pow_mem (Subgroup.mem_zpowers _) l
    rw [hl] at hm
    exact hm

include ha in
theorem generator_sum (f : G → ℂ) (hf : ∀ m : ℕ, f (a ^ m) = f a ^ m) :
    (∑ g ∈ Finset.univ.filter (fun g : G => Subgroup.zpowers g = Subgroup.zpowers a), f g) =
      (if f a = 1 then ((p.val ^ (n+1) : ℕ) : ℂ) else 0) -
      (if f a ^ p.val = 1 then ((p.val ^ n : ℕ) : ℂ) else 0) := by
  have sub : members (a ^ p.val) ⊆ members a := by
    intro x hx
    rw [mem_members] at hx ⊢
    exact Subgroup.zpowers_le_of_mem ((Subgroup.zpowers a).pow_mem
      (Subgroup.mem_zpowers a) p.val) hx
  have hf' : ∀ m : ℕ, f ((a ^ p.val) ^ m) = f (a ^ p.val) ^ m := by
    intro m
    rw [← pow_mul,hf,hf,pow_mul]
  rw [generation a p ha,Finset.sum_sdiff_eq_sub sub,cyclic_sum a f hf,
    cyclic_sum _ f hf',ha,power_order a p ha,hf]

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.cyclic_sum
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.generation
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.generator_sum
