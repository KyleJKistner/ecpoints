import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Recovering the frequencies of generated cyclic subgroups

An estimate for membership in each subgroup controls arbitrary
bounded tests of the generated subgroup. The loss is explicit and
polynomial in the group size when its exponent is bounded.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.CyclicTests
open Finset Subgroup
open scoped Classical
variable {G : Type} [Group G] [Fintype G]

def members (H : Subgroup G) : Finset G := univ.filter (· ∈ H)
def gen (H : Subgroup G) : Finset G := univ.filter (fun g => zpowers g = H)

theorem gen_in (H : Subgroup G) (x : G) : x ∈ gen H ↔ zpowers x = H := by simp [gen]
theorem members_in (H : Subgroup G) (x : G) : x ∈ members H ↔ x ∈ H := by simp [members]

theorem fibre_eq {D : Finset G} {H : Subgroup G} (h : ∀ x ∈ gen H, x ∈ D) :
    D.filter (fun x => zpowers x = H) = gen H := by
  ext x
  rw [mem_filter,gen_in]
  exact ⟨fun e => e.2,fun e => ⟨h x ((gen_in H x).mpr e),e⟩⟩

variable {f : G → ℝ} {ε : ℝ}

theorem partition_bound {D : Finset G} {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ H ∈ D.image zpowers, ∀ x ∈ gen H, x ∈ D)
    (hb : ∀ H ∈ D.image zpowers, |∑ x ∈ gen H, f x| ≤ B) :
    |∑ x ∈ D, f x| ≤ Fintype.card G * B := by
  have h : ∀ x ∈ D, zpowers x ∈ D.image zpowers := fun x hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to h]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_card_nsmul _ _ B (fun H hH => ?_)).trans ?_
  · rw [fibre_eq (hd H hH)]
    exact hb H hH
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_image_le.trans (card_le_univ _))) hB

theorem gen_bound (hε : 0 ≤ ε) (h : ∀ H : Subgroup G, |∑ x ∈ members H, f x| ≤ ε)
    (n : ℕ) {H : Subgroup G} (hn : Nat.card H ≤ n) :
    |∑ x ∈ gen H, f x| ≤ (1 + (Fintype.card G : ℝ))^n * ε := by
  induction n generalizing H with
  | zero =>
    exact False.elim (not_le.mpr Nat.card_pos hn)
  | succ n ih =>
    let D := (members H).filter fun x => ¬zpowers x = H
    have h' (J) (hJ : J ∈ D.image zpowers) : J < H := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hJ
      obtain ⟨hm,he⟩ := mem_filter.mp hx
      exact lt_of_le_of_ne (zpowers_le.mpr ((members_in _ _).mp hm)) he
    have hD : ∀ J ∈ D.image zpowers, ∀ x ∈ gen J, x ∈ D := by
      intro J hJ x hx
      have h₀ := h' J hJ
      have he : zpowers x = J := (gen_in J x).mp hx
      rw [← he] at h₀
      exact mem_filter.mpr ⟨(members_in _ _).mpr (zpowers_le.mp h₀.le),h₀.ne⟩
    have he : ∑ x ∈ gen H, f x = (∑ x ∈ members H, f x) - ∑ x ∈ D, f x := by
      apply eq_sub_iff_add_eq.mpr
      have hi : ∀ x ∈ gen H, x ∈ members H :=
        fun x hx => (members_in _ _).mpr (zpowers_le.mp ((gen_in _ _).mp hx).le)
      rw [← fibre_eq hi]
      exact sum_filter_add_sum_filter_not _ _ _
    have hc : 1 ≤ 1 + (Fintype.card G : ℝ) := by simp
    have hb : ε ≤ (1 + (Fintype.card G : ℝ))^n * ε :=
      le_mul_of_one_le_left hε (one_le_pow₀ hc)
    rw [he]
    apply (abs_sub _ _).trans
    refine (add_le_add ((h H).trans hb)
      (partition_bound (by positivity) hD (fun J hJ => ih (Nat.le_of_lt_succ
        ((Subgroup.card_lt_of_lt (h' J hJ)).trans_le hn))))).trans_eq ?_
    ring

theorem symmetric_test (hε : 0 ≤ ε) (h : ∀ H : Subgroup G, |∑ x ∈ members H, f x| ≤ ε)
    {n : ℕ} (hn : ∀ g : G, Nat.card (zpowers g) ≤ n)
    (w : G → ℝ) (hw : ∀ g, |w g| ≤ 1)
    (hs : ∀ g t, zpowers g = zpowers t → w g = w t) :
    |∑ g, w g * f g| ≤ Fintype.card G * ((1 + (Fintype.card G : ℝ))^n * ε) := by
  apply partition_bound (by positivity) (fun _ _ x _ => mem_univ x)
  intro H hH
  obtain ⟨t,_,rfl⟩ := mem_image.mp hH
  have he : ∑ g ∈ gen (zpowers t), w g * f g = w t * ∑ g ∈ gen (zpowers t), f g := by
    rw [mul_sum]
    exact sum_congr rfl fun g hg => congrArg (· * f g) (hs g t ((gen_in _ _).mp hg))
  rw [he,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hw _)).trans (gen_bound hε h n (hn t))

end MRField.CyclicTests
#print axioms MRField.CyclicTests.symmetric_test
