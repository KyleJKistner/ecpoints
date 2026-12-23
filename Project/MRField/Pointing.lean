import MRField.Profile

/-!
# Pointing at one and two distinct prime factors

Removing a marked prime only enlarges the remaining range. All sums
are finite and the argument allows vanishing local weights.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MRField.Euler
open Finset Real Filter
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {A c H X : ℝ}

def share (q w : V → ℝ) (s : Finset V) := val w s / val q s

theorem share_nn (u : Upper q w D A) {s : Finset V} (hs : s ⊆ D) :
    0 ≤ share q w s :=
  div_nonneg (val_nonneg (fun i hi => u.nonneg _ (hs hi))) (val_pos u.one _).le

theorem overcount (u : Upper q w D A) (f : Finset V → V → ℝ)
    (hf : ∀ s v, 0 ≤ f s v) :
    ∑ s ∈ D.powerset, share q w s * ∑ i ∈ s, f (s.erase i) i ≤
    ∑ i ∈ D, w i / q i * ∑ t ∈ D.powerset, share q w t * f t i := by
  simp_rw [mul_sum]
  rw [pick,Finset.sum_comm (s := D)]
  apply sum_le_sum
  intro t ht
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show D \ t ⊆ D from sdiff_subset)
    (fun i hi _ => mul_nonneg (div_nonneg (u.nonneg _ hi) (u.positive i).le)
      (mul_nonneg (share_nn u (mem_powerset.mp ht)) (hf t i))))
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  have he := (mem_sdiff.mp hi).2
  rw [erase_insert he,share,share,val_insert he,val_insert he,mul_div_mul_comm,mul_assoc]

theorem once (u : Upper q w D A) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    ∑ s ∈ D.powerset, share q w s * ∑ v ∈ s, f v ≤
      (∑ v ∈ D, w v / q v * f v) * harmonic q w D := by
  apply (overcount u (fun _ => f) (fun _ => hf)).trans
  rw [expand,sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro v hv
  rw [← sum_mul]
  unfold share
  ring

theorem pair (u : Upper q w D A) (f : V → V → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    ∑ s ∈ D.powerset, share q w s * ∑ i ∈ s, ∑ j ∈ s.erase i, f i j ≤
      (∑ i ∈ D, w i / q i * ∑ j ∈ D, w j / q j * f i j) * harmonic q w D := by
  apply (overcount u (fun t i => ∑ j ∈ t, f i j) (fun t i =>
    sum_nonneg (fun j _ => hf i j))).trans
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (once u _ (hf i))
    (div_nonneg (u.nonneg _ hi) (u.positive i).le)

def PairEvent (E : V → V → Prop) (s : Finset V) :=
  ∃ i ∈ s, ∃ j ∈ s.erase i, E i j

theorem pair_bound (u : Upper q w D A) (hx : 0 ≤ X)
    (E : V → V → Prop) {δ : ℝ} (hc : ∀ i ∈ D, reciprocal q w (D.filter (E i)) ≤ δ) :
    event q w D X (PairEvent E) ≤ X * (δ * reciprocal q w D * harmonic q w D) := by
  let f := fun i j => if E i j then (1:ℝ) else 0
  have hf (i j) : 0 ≤ f i j := by unfold f; split <;> simp
  have h : ∑ i ∈ D, w i / q i * ∑ j ∈ D, w j / q j * f i j ≤ δ * reciprocal q w D := by
    rw [reciprocal,mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_comm δ]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (u.nonneg _ hi) (u.positive i).le)
    simpa only [reciprocal,sum_filter,f,mul_ite,mul_zero,mul_one] using hc i hi
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((pair u f hf).trans (mul_le_mul_of_nonneg_right h u.harm_pos.le)) hx)
  rw [event,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show (window q D X).filter (PairEvent E) ⊆ D.powerset from
      (filter_subset _ _).trans (filter_subset _ _)) (fun s hs _ => mul_nonneg hx <|
        mul_nonneg (share_nn u (mem_powerset.mp hs))
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hf _ _)))
  apply sum_le_sum
  intro s hs
  obtain ⟨hw,i,hi,j,hj,he⟩ := mem_filter.mp hs
  obtain ⟨hd,hs⟩ := mem_window.mp hw
  have hm : 1 ≤ ∑ i ∈ s, ∑ j ∈ s.erase i, f i j := by
    apply le_trans _ (single_le_sum (fun _ _ => sum_nonneg (fun _ _ => hf _ _)) hi)
    apply le_trans _ (single_le_sum (fun _ _ => hf i _) hj)
    simp [f,he]
  have hl : val w s = val q s * (share q w s * 1) := by
    rw [mul_one,share,mul_div_cancel₀ _ (val_pos u.one _).ne']
  exact hl.le.trans (mul_le_mul hs
    (mul_le_mul_of_nonneg_left hm (share_nn u hd)) (by simpa using share_nn u hd) hx)

end MRField.Euler
#print axioms MRField.Euler.pair_bound
