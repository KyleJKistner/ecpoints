import MRField.Fractions

/-!
# Selecting a positive-density fibre
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open Finset Filter
open scoped Classical

namespace Sampling

variable {α β : Type} {s t : Set α} {ε : ℝ}

def fibre (s : Set α) (c : α → β) (u : β) := {x ∈ s | c x = u}

theorem fibre_sum (hs : s.Finite) (c : α → β) (b : Finset β) (hb : ∀ i ∈ s, c i ∈ b) :
    (s.ncard : ℝ) = ∑ u ∈ b, ((fibre s c u).ncard : ℝ) := by
  have h : ∀ i ∈ hs.toFinset, c i ∈ b := fun i hi => hb i (hs.mem_toFinset.mp hi)
  rw [Set.ncard_eq_toFinset_card s hs,card_eq_sum_card_fiberwise h,Nat.cast_sum]
  apply sum_congr rfl
  intro u _
  have he : fibre s c u = ↑(hs.toFinset.filter (fun x => c x = u)) := by
    ext x
    simp [fibre]
  rw [he,Set.ncard_coe_finset]

theorem pigeon (ht : t.Finite) (h : s ⊆ t) (c : α → β)
    (he : 0 ≤ ε) (hε : ε * t.ncard < (s.ncard : ℝ)) :
    ∃ x ∈ s, ε * (fibre t c (c x)).ncard < ((fibre s c (c x)).ncard : ℝ) := by
  by_contra! hc
  let b := ht.toFinset.image c
  have hb : ∀ x ∈ t, c x ∈ b := fun x hx => mem_image_of_mem _ (ht.mem_toFinset.mpr hx)
  apply hε.not_ge
  rw [fibre_sum (ht.subset h) c b (fun x hx => hb x (h hx)),fibre_sum ht c b hb,mul_sum]
  apply sum_le_sum
  intro u hu
  by_cases hf : (fibre s c u).Nonempty
  · obtain ⟨x,hx,rfl⟩ := hf
    exact hc x hx
  · rw [Set.not_nonempty_iff_eq_empty.mp hf,Set.ncard_empty,Nat.cast_zero]
    positivity

end Sampling
end MRField
#print axioms MRField.Sampling.pigeon
