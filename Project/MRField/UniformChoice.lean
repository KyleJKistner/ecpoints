import MRField.Observed
import Mathlib.Algebra.BigOperators.Expect

/-!
# Uniform estimates for arbitrary tests of all outgoing readings
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sites
open Finset Frobenius
open scoped BigOperators
variable {Ω G : Type} [Fintype Ω] [Fintype G] {Y δ c : ℝ} {p : Ω → G}

theorem Law.exists (h : Law p Y δ c) (B : Finset G) (hb : B.Nonempty) :
    Nonempty {x : Ω // p x ∈ B} := by
  have hv := (h B hb (fun _ => 0) (fun _ => ⟨le_rfl,zero_le_one⟩)).2.1
  exact Nat.card_pos_iff.mp (Nat.cast_pos.mp hv) |>.1

theorem Law.surjective (h : Law p Y δ c) : Function.Surjective p := by
  intro g
  obtain ⟨x,hx⟩ := h.exists {g} (singleton_nonempty _)
  exact ⟨x,mem_singleton.mp hx⟩

theorem aggregate_sum (p : Ω → G) (B : Finset G) (f : G → ℝ) :
    aggregate p B f = ∑ u : {x : Ω // p x ∈ B}, f (p u.val) := by
  rw [aggregate]
  simp only [gate]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun _ => by simp) (fun u => f (p u))

theorem Law.conditional (h : Law p Y δ c) (B : Finset G) (hb : B.Nonempty)
    (f : G → ℝ) (hf : ∀ g, 0 ≤ f g ∧ f g ≤ 1) :
    |(𝔼 u : {x : Ω // p x ∈ B}, f (p u.val)) - 𝔼 g ∈ B, f g| ≤ 8*δ := by
  have ht := (h B hb f hf).2.2
  rw [aggregate_sum,Nat.card_eq_fintype_card] at ht
  rwa [Fintype.expect_eq_sum_div_card,expect_eq_sum_div_card]

theorem Law.mean [Nonempty G] (h : Law p Y δ c)
    (f : G → ℝ) (hf : ∀ g, 0 ≤ f g ∧ f g ≤ 1) :
    |(𝔼 u, f (p u)) - 𝔼 g, f g| ≤ 8*δ := by
  have ht := (h univ univ_nonempty f hf).2.2
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  simpa [aggregate,gate,Nat.card_eq_fintype_card,Fintype.card_subtype] using ht

theorem Law.replace [CommGroup G] (h : Law p Y δ c) (b : G)
    (f : G → ℝ) (hf : ∀ g, 0 ≤ f g ∧ f g ≤ 1) :
    |(𝔼 u, f (b / p u)) - 𝔼 g, f g| ≤ 8*δ := by
  have he : (𝔼 g, f (b/g)) = 𝔼 g, f g :=
    Fintype.expect_equiv (Equiv.divLeft b) _ _ fun _ => rfl
  exact he ▸ h.mean (fun g => f (b/g)) (fun _ => hf _)

end Sites
end MRField
#print axioms MRField.Sites.Law.replace
#print axioms MRField.Sites.Law.conditional
