import Bridge.ConductorWeights
import Bridge.ConductorSpace
import Bridge.PowerLocalMarked

/-!
# A full projected inertia type and the order of every projected type

For the quotient of order p^(k+1), lift the standard generator and take
its cyclic subgroup. At a marked prime the image of inertia is determined
by its subgroup in G. The same exponent therefore works for each marking
of a given type, including types whose projection is trivial.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6600

namespace ECPoints.PowerLocal.Pivot
open ECPoints.Conductor ECPoints.Statement
open scoped Classical
attribute [local instance] isGalois_fixedField

variable {G : Type} [CommGroup G] (p : Nat.Primes) (k : ℕ)
variable (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))) (C : Subgroup G)

theorem target_card : Nat.card (Multiplicative (ZMod (p.val ^ (k + 1)))) = p.val ^ (k + 1) :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)

/-- The exponent k_C of the projected subgroup, with value 0 for the trivial image. -/
def degree : ℕ := (Nat.card (C.map ℓ)).factorization p.val

theorem degree_spec :
    degree p k ℓ C ≤ k + 1 ∧ Nat.card (C.map ℓ) = p.val ^ degree p k ℓ C := by
  have hd := (C.map ℓ).card_subgroup_dvd_card
  rw [target_card] at hd
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow p.property).mp hd
  rw [degree, he, Nat.factorization_pow_self p.property]
  exact ⟨hj, rfl⟩

theorem card_map : Nat.card (C.map ℓ) = p.val ^ degree p k ℓ C :=
  (degree_spec p k ℓ C).2

theorem degree_pos_iff : 0 < degree p k ℓ C ↔ C.map ℓ ≠ ⊥ := by
  rw [ne_eq, ← Subgroup.card_eq_one, card_map, Nat.pos_iff_ne_zero]
  apply not_congr
  exact ⟨fun h => by rw [h, pow_zero], fun h =>
    Nat.pow_right_injective p.property.two_le (h.trans (pow_zero _).symm)⟩

theorem degree_full_iff : degree p k ℓ C = k + 1 ↔ C.map ℓ = ⊤ := by
  rw [← (C.map ℓ).card_eq_iff_eq_top, target_card, card_map]
  exact (Nat.pow_right_injective p.property.two_le).eq_iff.symm

theorem image_generator {g : G} (hg : Subgroup.zpowers g = C) :
    Subgroup.zpowers (ℓ g) = C.map ℓ := by
  rw [← hg, MonoidHom.map_zpowers]

theorem generator_order {g : G} (hg : Subgroup.zpowers g = C) :
    orderOf (ℓ g) = p.val ^ degree p k ℓ C := by
  rw [← Nat.card_zpowers, image_generator p k ℓ C hg, card_map]

variable [Fintype G]

theorem cyclic_card (hG : IsPGroup p.val G) (hC : C ∈ cyclicSubgroups G) :
    ∃ n : ℕ, Nat.card C = p.val ^ (n + 1) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (hG.to_subgroup C)
  cases n with
  | zero =>
    exact False.elim (((mem_cyclicSubgroups G).mp hC).1
      (Subgroup.card_eq_one.mp (hn.trans (pow_zero _))))
  | succ n => exact ⟨n, hn⟩

/-- A single inertia type mapping onto the quotient, chosen independently
of the field and prime. -/
theorem exists_full (hG : IsPGroup p.val G) (hs : Function.Surjective ℓ) :
    ∃ C ∈ cyclicSubgroups G, ∃ n : ℕ,
      Nat.card C = p.val ^ (n + 1) ∧ C.map ℓ = ⊤ := by
  obtain ⟨g, hg⟩ := hs (Multiplicative.ofAdd 1)
  have horder : orderOf (ℓ g) = p.val ^ (k + 1) := by
    rw [hg, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hne : g ≠ 1 := by
    intro he
    rw [he, map_one, orderOf_one] at horder
    exact (one_lt_pow₀ p.property.one_lt (Nat.succ_ne_zero k)).ne horder
  have hC := zpowers_mem_cyclicSubgroups G hne
  obtain ⟨n, hn⟩ := cyclic_card p _ hG hC
  refine ⟨_, hC, n, hn, ?_⟩
  rw [← Subgroup.card_eq_iff_eq_top, MonoidHom.map_zpowers, Nat.card_zpowers, target_card]
  exact horder

/-- This is the inertia image used by PowerLocal.Schedule and PowerLocal.stage. -/
theorem image (φ : MarkedExt G) (q : Nat.Primes) :
    inertiaImage p k (ℓ.comp φ.val) q = (Marked.inertiaImage (galEquiv φ) q).map ℓ := by
  rw [marked_inertiaImage_eq, Subgroup.map_map]
  rfl

variable {C} {φ : MarkedExt G} {q : Nat.Primes}
  (hC : Marked.inertiaImage (galEquiv φ) q = C)
include hC

theorem image_of_type :
    inertiaImage p k (ℓ.comp φ.val) q = C.map ℓ := by rw [image, hC]

theorem size :
    Nat.card (inertiaImage p k (ℓ.comp φ.val) q) = p.val ^ degree p k ℓ C := by
  rw [image_of_type p k ℓ hC, card_map]

theorem full (hfull : C.map ℓ = ⊤) :
    inertiaImage p k (ℓ.comp φ.val) q = ⊤ :=
  (image_of_type p k ℓ hC).trans hfull

theorem nontrivial (hn : C.map ℓ ≠ ⊥) :
    0 < degree p k ℓ C ∧ degree p k ℓ C ≤ k + 1 ∧
      Nat.card (inertiaImage p k (ℓ.comp φ.val) q) = p.val ^ degree p k ℓ C :=
  ⟨(degree_pos_iff p k ℓ C).mpr hn, (degree_spec p k ℓ C).1, size p k ℓ hC⟩

end ECPoints.PowerLocal.Pivot
