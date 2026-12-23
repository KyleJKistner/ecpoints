import MRField.Pointing
import MRField.Advantage

/-!
# A short multiplicative interval of integer norms

The extra parameter δ is the relative width. The lower bound on δ*q
absorbs the endpoint and also handles distinct prime ideals with equal norm.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Primes
open Finset Real Prime.PIT
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {n : ℕ} {S D : Finset (FinPlace K)}

variable {δ M : ℝ} {g : FinPlace K → ℝ}

theorem fiber_norm (B : Finset (FinPlace K)) (a : ℕ) :
    ((B.filter (fun v => v.asIdeal.absNorm = a)).card : ℝ) ≤ degree K := by
  by_cases h : (B.filter (fun v => v.asIdeal.absNorm = a)).Nonempty
  · obtain ⟨u,hu⟩ := h
    have : Fact u.resPrime.val.Prime := ⟨u.resPrime.property⟩
    apply Nat.cast_le.mpr
    apply le_trans _ (card_pPlaces_le K u.resPrime.val)
    apply card_le_card
    intro v hv
    have he := (mem_filter.mp hv).2.trans (mem_filter.mp hu).2.symm
    rw [v.absNorm_eq,u.absNorm_eq] at he
    apply mem_pPlaces.mpr
    apply (Nat.prime_dvd_prime_iff_eq v.resPrime.property u.resPrime.property).mp
    apply v.resPrime.property.dvd_of_dvd_pow
    rw [← he]
    exact dvd_pow_self _ v.f_pos.ne'
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
  exact (degree_pos K).le

def near (δ : ℝ) (v w : FinPlace K) : Prop :=
  1 ≤ δ*q v ∧ q v ≤ q w ∧ q w ≤ (1+δ)*q v

theorem nearby (v : FinPlace K) (D : Finset (FinPlace K)) (hδ : 0 ≤ δ) :
    ((D.filter (near δ v)).card : ℝ) ≤ 2 * (δ*q v) * degree K := by
  let B := D.filter (near δ v)
  by_cases h : 1 ≤ δ*q v
  · let I := Icc v.asIdeal.absNorm (v.asIdeal.absNorm + ⌊δ*q v⌋₊)
    have hi (w) (hw : w ∈ B) : w.asIdeal.absNorm ∈ I := by
      obtain ⟨_,_,hl,hr⟩ := mem_filter.mp hw
      have hm : v.asIdeal.absNorm ≤ w.asIdeal.absNorm := Nat.cast_le.mp hl
      refine mem_Icc.mpr ⟨hm,?_⟩
      have hs : w.asIdeal.absNorm - v.asIdeal.absNorm ≤ ⌊δ*q v⌋₊ := by
        apply Nat.le_floor
        rw [Nat.cast_sub hm]
        exact sub_le_iff_le_add.mpr (by change q w ≤ δ*q v + q v; linarith)
      omega
    have he : (B.card : ℝ) =
        ∑ a ∈ I, ((B.filter fun w => w.asIdeal.absNorm = a).card : ℝ) := by
      have hg := sum_fiberwise_of_maps_to hi (fun _ => (1:ℝ))
      simpa using hg.symm
    have hc : (I.card : ℝ) ≤ 2 * (δ*q v) := by
      have hr : I.card = ⌊δ*q v⌋₊ + 1 := by unfold I; rw [Nat.card_Icc]; omega
      rw [hr,Nat.cast_add,Nat.cast_one]
      linarith [Nat.floor_le (zero_le_one.trans h)]
    rw [show D.filter (near δ v) = B from rfl,he]
    apply (sum_le_sum fun a _ => fiber_norm B a).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (degree_pos _).le
  have he : D.filter (near δ v) = ∅ := filter_false_of_mem fun _ _ hg => h hg.1
  have hp := zero_lt_one.trans (large v)
  have := degree_pos K
  rw [he,card_empty,Nat.cast_zero]
  positivity

theorem close_weight (v : FinPlace K) (hδ : 0 ≤ δ) (hm : 0 ≤ M)
    (hg : ∀ w ∈ D, 0 ≤ g w ∧ g w ≤ M) :
    Euler.reciprocal q g (D.filter (near δ v)) ≤ (2*M*degree K)*δ := by
  have hv := zero_lt_one.trans (large v)
  apply le_trans (b := ∑ _ ∈ D.filter (near δ v), M / q v)
  · apply sum_le_sum
    intro w hw
    obtain ⟨hw,_,hl,_⟩ := mem_filter.mp hw
    exact div_le_div₀ hm (hg w hw).2 hv hl
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (nearby v D hδ) (div_nonneg hm hv.le)).trans_eq
    (by field_simp)

theorem close_pairs {A X : ℝ} (u : Euler.Upper q g D A) (hx : 0 ≤ X)
    (hδ : 0 ≤ δ) (hm : 0 ≤ M) (hg : ∀ w ∈ D, g w ≤ M) :
    Euler.event q g D X (Euler.PairEvent (near δ)) ≤
      X * ((2*M*degree K)*δ * Euler.reciprocal q g D * Euler.harmonic q g D) :=
  Euler.pair_bound u hx _ (fun v _ =>
    close_weight v hδ hm (fun w hw => ⟨u.nonneg _ hw,hg w hw⟩))

end Primes
end MRField
#print axioms MRField.Primes.close_pairs
