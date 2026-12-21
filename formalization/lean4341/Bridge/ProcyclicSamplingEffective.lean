import Bridge.ProcyclicSamplingModel

/-!
# The effectiveness condition on the cyclic side of an exposure

The roots criterion and the exact count are proved for every 0 ≤ k ≤ a,
including the trivial character and the always-effective case.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical


variable (p : Nat.Primes) (a k : ℕ)

abbrev Cyclic := Multiplicative (ZMod (p.val ^ a))

def Effective (c : Cyclic p a) : Prop := p.val ^ (a-k) ∣ c.toAdd.val

theorem effective_root (hk : k ≤ a) {R : Type*} [CommMonoid R]
    {u : R} (hu : IsPrimitiveRoot u (p.val ^ a)) (c : Cyclic p a) :
    Effective p a k c ↔ (u ^ c.toAdd.val) ^ (p.val ^ k) = 1 := by
  rw [Effective,← pow_mul,hu.pow_eq_one_iff_dvd,mul_comm]
  have he : p.val ^ a = p.val ^ k * p.val ^ (a-k) := by
    rw [← pow_add,Nat.add_sub_of_le hk]
  exact (Nat.mul_dvd_mul_iff_left (pow_pos p.property.pos k)).symm.trans
    (by rw [← he])

theorem cyclic_card : Nat.card (Cyclic p a) = p.val ^ a :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)

def reduce : ZMod (p.val ^ a) →+ ZMod (p.val ^ (a-k)) :=
  (ZMod.castHom (pow_dvd_pow p.val (Nat.sub_le a k)) _).toAddMonoidHom

theorem effective_iff (c : Cyclic p a) :
    Effective p a k c ↔ c.toAdd ∈ (reduce p a k).ker := by
  let d := pow_dvd_pow p.val (Nat.sub_le a k)
  change p.val ^ (a-k) ∣ c.toAdd.val ↔ ZMod.castHom d _ c.toAdd = 0
  rw [← ZMod.natCast_eq_zero_iff]
  have h := map_natCast (ZMod.castHom d (ZMod (p.val ^ (a-k)))) c.toAdd.val
  rw [ZMod.natCast_zmod_val] at h
  rw [h]

theorem effective_card (hk : k ≤ a) :
    Nat.card {c : Cyclic p a // Effective p a k c} = p.val ^ k := by
  let e : {c : Cyclic p a // Effective p a k c} ≃ (reduce p a k).ker :=
    Multiplicative.toAdd.subtypeEquiv (effective_iff p a k)
  have hs : Function.Surjective (reduce p a k) :=
    ZMod.castHom_surjective (pow_dvd_pow p.val (Nat.sub_le a k))
  have ht := (reduce p a k).ker.card_mul_index
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hs,AddSubgroup.card_top,
    Nat.card_zmod,Nat.card_zmod] at ht
  rw [Nat.card_congr e]
  apply Nat.mul_right_cancel (pow_pos p.property.pos (a-k))
  rw [ht,← pow_add,Nat.add_sub_of_le hk]

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.effective_root
#print axioms ECPoints.Curve.Sampling.cyclic_card
#print axioms ECPoints.Curve.Sampling.effective_iff
#print axioms ECPoints.Curve.Sampling.effective_card
