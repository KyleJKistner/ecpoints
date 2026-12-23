import MRField.Rotate

/-!
# An explicit finite Chebotarev reduction

This form applies to weighted finite lists, including repetitions
from the choice of extensions of a place.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.CyclicTests
open Finset Subgroup
open scoped Classical
variable {G : Type} [Group G] [Fintype G]

variable {ι : Type}

def loss (G : Type) [Fintype G] (n : ℕ) : ℝ :=
  (Fintype.card G : ℝ) * (1 + (Fintype.card G : ℝ))^n

theorem card_members (H : Subgroup G) : (members H).card = Nat.card H := by
  have e : ↥(members H) ≃ ↥H := Equiv.subtypeEquivRight (fun x => members_in H x)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr e

theorem subgroup_law (s : Finset ι) (σ : ι → G) (w : ι → ℝ) {ε c : ℝ} (hε : 0 ≤ ε)
    (h : ∀ H : Subgroup G, |(∑ i ∈ s with σ i ∈ H, w i) - c * Nat.card H| ≤ ε)
    {n : ℕ} [NeZero n] (hn : ∀ g : G, g^n = 1)
    (f : G → ℝ) (hf : ∀ g, |f g| ≤ 1) :
    |(∑ i ∈ s, w i * randomize n f (σ i)) - c * ∑ g, f g| ≤ loss G n * ε := by
  let d (g : G) := (∑ i ∈ s with σ i = g, w i) - c
  have hh (H : Subgroup G) : |∑ g ∈ members H, d g| ≤ ε := by
    have he : s.filter (fun i => σ i ∈ members H) = s.filter (fun i => σ i ∈ H) := by
      ext i
      simp only [mem_filter,members_in]
    simp only [d,sum_sub_distrib,sum_const,nsmul_eq_mul,card_members]
    rw [sum_fiberwise_eq_sum_filter s (members H) σ w,he,mul_comm]
    exact h H
  have hi (g : G) : Nat.card (zpowers g) ≤ n := by
    rw [Nat.card_eq_fintype_card,Fintype.card_zpowers]
    exact Nat.le_of_dvd (NeZero.pos n) (orderOf_dvd_of_pow_eq_one (hn g))
  have he : (∑ g, randomize n f g * d g) =
      (∑ i ∈ s, w i * randomize n f (σ i)) - c * ∑ g, f g := by
    simp only [d,mul_sub,sum_sub_distrib,← sum_mul,randomize_sum hn]
    rw [mul_comm c,← sum_fiberwise_of_maps_to (s := s) (g := σ) (fun i _ => mem_univ (σ i))]
    congr 1
    apply sum_congr rfl
    intro g _
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2,mul_comm]
  rw [← he,loss,mul_assoc]
  exact symmetric_test hε hh hi _ (randomize_abs n f hf) (randomize_eq hn f)

end MRField.CyclicTests
#print axioms MRField.CyclicTests.subgroup_law
