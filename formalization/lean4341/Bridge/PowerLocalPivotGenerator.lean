import Bridge.PowerLocalPivot

/-!
# The normalized generator of a projected inertia type

The cyclic quotient is written multiplicatively. For a subgroup of
projected order p^j its standard generator is the residue p^(k+1-j).
It lifts to a generator of the original cyclic p-group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6600

namespace ECPoints.PowerLocal.Pivot
open ECPoints.Conductor ECPoints.Statement
open scoped Classical
attribute [local instance] isGalois_fixedField

variable {G : Type} [CommGroup G] (p : Nat.Primes) (k : ℕ)

def standard (j : ℕ) : Multiplicative (ZMod (p.val ^ (k + 1))) :=
  Multiplicative.ofAdd ↑(p.val ^ (k + 1 - j))

theorem standard_pow (j : ℕ) :
    standard p k j = (Multiplicative.ofAdd 1) ^ (p.val ^ (k + 1 - j)) := by
  rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  rfl

theorem standard_order {j : ℕ} (hj : j ≤ k + 1) :
    orderOf (standard p k j) = p.val ^ j := by
  rw [standard_pow, orderOf_pow_of_dvd (pow_pos p.property.pos _).ne']
  · rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    exact Nat.div_eq_of_eq_mul_right (pow_pos p.property.pos _) (Nat.pow_sub_mul_pow p.val hj).symm
  · rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    exact pow_dvd_pow _ (Nat.sub_le _ _)

variable (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))) (C : Subgroup G)

theorem degree_le_height {h : ℕ} (hc : Nat.card C = p.val ^ h) :
    degree p k ℓ C ≤ h := by
  have hd := C.card_map_dvd ℓ
  rw [hc, card_map] at hd
  exact (Nat.pow_dvd_pow_iff_le_right p.property.one_lt).mp hd

theorem map_index : (C.map ℓ).index = p.val ^ (k + 1 - degree p k ℓ C) := by
  have hi := (C.map ℓ).index_mul_card
  rw [target_card, card_map] at hi
  exact Nat.mul_right_cancel (pow_pos p.property.pos _)
    (hi.trans (Nat.pow_sub_mul_pow p.val (degree_spec p k ℓ C).1).symm)

theorem map_standard : C.map ℓ = Subgroup.zpowers (standard p k (degree p k ℓ C)) := by
  have hm := (C.map ℓ).pow_index_mem (Multiplicative.ofAdd 1)
  rw [map_index, ← standard_pow] at hm
  symm
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hm)
  rw [card_map, Nat.card_zpowers, standard_order p k (degree_spec p k ℓ C).1]

variable [Fintype G]

/-- Existence of the marking generator c_C in the paper. When the projected
order is 1, every generator of C maps to the standard value. -/
theorem normalized_generator (hG : IsPGroup p.val G) (hC : C ∈ cyclicSubgroups G) :
    ∃ g : G, Subgroup.zpowers g = C ∧ ℓ g = standard p k (degree p k ℓ C) := by
  obtain ⟨g, hg⟩ := C.isCyclic_iff_exists_zpowers_eq_top.mp ((mem_cyclicSubgroups G).mp hC).2
  have hs : standard p k (degree p k ℓ C) ∈ C.map ℓ :=
    (map_standard p k ℓ C).ge (Subgroup.mem_zpowers _)
  by_cases hn : C.map ℓ = ⊥
  · have hx : ℓ g ∈ C.map ℓ := (image_generator p k ℓ C hg).le (Subgroup.mem_zpowers _)
    rw [hn] at hs hx
    exact ⟨g, hg, (Subgroup.mem_bot.mp hx).trans (Subgroup.mem_bot.mp hs).symm⟩
  rw [← image_generator p k ℓ C hg] at hs
  obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr hs
  change ℓ g ^ m = standard p k (degree p k ℓ C) at hm
  have ho : orderOf (ℓ g ^ m) = orderOf (ℓ g) := by
    rw [hm, standard_order p k (degree_spec p k ℓ C).1, generator_order p k ℓ C hg]
  have hc : p.val.Coprime m := by
    refine p.property.coprime_iff_not_dvd.mpr fun hpm => ?_
    have hd : p.val ∣ orderOf (ℓ g) := by
      rw [generator_order p k ℓ C hg]
      exact dvd_pow_self _ ((degree_pos_iff p k ℓ C).mpr hn).ne'
    have hp : p.val ≤ Nat.gcd (orderOf (ℓ g)) m :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left m (orderOf_pos _)) (Nat.dvd_gcd hd hpm)
    rw [orderOf_pow] at ho
    exact (Nat.div_lt_self (orderOf_pos (ℓ g)) (p.property.one_lt.trans_le hp)).ne ho
  refine ⟨g ^ m, ?_, by rw [map_pow]; exact hm⟩
  apply Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr (C.pow_mem (hg.le (Subgroup.mem_zpowers g)) m))
  rw [Nat.card_zpowers, (hG.orderOf_coprime hc g).orderOf_pow, ← Nat.card_zpowers, hg]

theorem inertia_standard {C : Subgroup G} {φ : MarkedExt G} {q : Nat.Primes}
    (hC : Marked.inertiaImage (galEquiv φ) q = C) :
    inertiaImage p k (ℓ.comp φ.val) q = Subgroup.zpowers (standard p k (degree p k ℓ C)) :=
  (image_of_type p k ℓ hC).trans (map_standard p k ℓ C)

end ECPoints.PowerLocal.Pivot
