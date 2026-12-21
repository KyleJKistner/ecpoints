import Selmer.Boxes

/-!
# Square-free conductor counts before any conditioning

The local weight is the number of admissible marks above a rational prime.
The finite pool may contain irrelevant primes or primes with weight zero.
The height is the conductor bound after fixing the factors at the bad places.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Conductors
open Finset Support
open scoped Classical

variable {P a t : Finset ℕ} {N : ℕ} {good : ℕ → Prop} (w : ℕ → ℕ)

def supports (P : Finset ℕ) (N : ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter fun s => rad s ≤ N

theorem mem_supports : t ∈ supports P N ↔ t ⊆ P ∧ rad t ≤ N := by
  simp [supports]

def wt (s : Finset ℕ) := ∏ q ∈ s, w q

def count (P : Finset ℕ) (N : ℕ) : ℕ :=
  ∑ s ∈ supports P N, wt w s

def through (P : Finset ℕ) (N : ℕ) (a : Finset ℕ) : ℕ :=
  ∑ s ∈ (supports P N).filter (a ⊆ ·), wt w s

theorem prime_mem {p : ℕ} (hp : Prime p) (ht : Admissible good t) (h : p ∣ rad t) :
    p ∈ t := by
  induction t using Finset.induction_on with
  | empty => exact (hp.not_dvd_one (by simpa [rad] using h)).elim
  | @insert q t hq ih =>
    rw [show rad (insert q t) = q * rad t from prod_insert hq] at h
    rcases hp.dvd_or_dvd h with he|he
    · have hq' := (ht q (mem_insert_self _ _)).1
      exact mem_insert.mpr (Or.inl (Nat.dvd_antisymm he
        (hp.irreducible.dvd_symm hq'.irreducible he)))
    · exact mem_insert_of_mem (ih (ht.subset (subset_insert q t)) he)

theorem divides_iff (ha : Admissible good a) (ht : Admissible good t) :
    rad a ∣ rad t ↔ a ⊆ t := by
  refine ⟨fun h p hp => prime_mem (ha p hp).1 ht ?_, prod_dvd_prod_of_subset _ _ _⟩
  exact dvd_trans (dvd_prod_of_mem (fun q : ℕ => q) hp) h

/-- Exact count. The remaining support must avoid the removed primes. -/
theorem split (ha : a ⊆ P) (h : 0 < rad a) :
    through w P N a = wt w a *
      ∑ r ∈ (supports P (N / rad a)).filter (Disjoint a), wt w r := by
  rw [through, mul_sum]
  refine sum_bij' (fun t _ => t \ a) (fun r _ => a ∪ r) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hs,has⟩ := mem_filter.mp hs
    obtain ⟨hp,hn⟩ := mem_supports.mp hs
    refine mem_filter.mpr ⟨mem_supports.mpr ⟨sdiff_subset.trans hp, ?_⟩,
      disjoint_sdiff_self_right⟩
    rw [Nat.le_div_iff_mul_le h, show rad (s \ a) * rad a = rad s from prod_sdiff has]
    exact hn
  · intro r hr
    obtain ⟨hr,hd⟩ := mem_filter.mp hr
    obtain ⟨hp,hn⟩ := mem_supports.mp hr
    refine mem_filter.mpr ⟨mem_supports.mpr ⟨union_subset ha hp, ?_⟩, subset_union_left⟩
    rw [show rad (a ∪ r) = rad a * rad r from prod_union hd, mul_comm]
    exact (Nat.le_div_iff_mul_le h).mp hn
  · intro s hs
    exact union_sdiff_of_subset (mem_filter.mp hs).2
  · intro r hr
    have hd := disjoint_left.mp (mem_filter.mp hr).2
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun e => e.1.resolve_left e.2, fun hx => ⟨Or.inr hx, fun hh => hd hh hx⟩⟩
  · intro s hs
    rw [mul_comm]
    exact (prod_sdiff (mem_filter.mp hs).2).symm

theorem upper (h : 0 < rad a) :
    through w P N a ≤ wt w a * count w P (N / rad a) := by
  by_cases ha : a ⊆ P
  · rw [split w ha h]
    exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
  · have he : (supports P N).filter (a ⊆ ·) = ∅ := by
      ext s
      simp only [not_mem_empty, iff_false]
      intro hs
      exact ha ((mem_filter.mp hs).2.trans (mem_supports.mp (mem_filter.mp hs).1).1)
    simp [through,he]

set_option maxHeartbeats 600000 in
/-- This also applies to joint one- and two-prime estimates. The only
overcount consists of completions reusing a prescribed prime. -/
theorem lower (ha : a ⊆ P) (h : 0 < rad a) :
    wt w a * count w P (N / rad a) ≤ through w P N a +
      wt w a * ∑ p ∈ a, through w P (N / rad a) {p} := by
  rw [split w ha h, ← mul_add]
  apply Nat.mul_le_mul_left
  simp only [count, through, sum_filter]
  rw [sum_comm (s := a), ← sum_add_distrib]
  apply sum_le_sum
  intro s _
  by_cases hd : Disjoint a s
  · rw [if_pos hd]
    exact Nat.le_add_right _ _
  rw [if_neg hd, zero_add]
  obtain ⟨p,hp,hps⟩ := not_disjoint_iff.mp hd
  have he : {p} ⊆ s := singleton_subset_iff.mpr hps
  have hh := single_le_sum (f := fun q : ℕ => if {q} ⊆ s then wt w s else 0) (fun _ _ => Nat.zero_le _) hp
  simp only [if_pos he] at hh
  exact hh


/-- A common linear majorant up to N and a comparison at N. For a
summatory function of size c x (log x)^b, b ≥ 0, H can depend on N.
Only the ratio C is used by the exceptional-field argument. -/
structure Growth (P : Finset ℕ) (N : ℕ) (C H : ℚ) : Prop where
  nonneg : 0 ≤ H
  majorant : ∀ n ≤ N, (count w P n : ℚ) ≤ H * n
  total : H * N ≤ C * count w P N

variable {w : ℕ → ℕ} {C H : ℚ}

theorem Growth.at_quotient (h : Growth w P N C H) {r : ℕ} :
    (count w P (N/r) : ℚ) * r ≤ H * N := by
  apply (mul_le_mul_of_nonneg_right (h.majorant _ (Nat.div_le_self N r))
    (Nat.cast_nonneg _)).trans
  rw [mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_mul_le_self N r)) h.nonneg

theorem Growth.divisor (h : Growth w P N C H) (ha : 0 < rad a) :
    (through w P N a : ℚ) * rad a ≤ C * count w P N * wt w a := by
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ) |>.mpr
    (upper (N := N) (P := P) w ha)) (Nat.cast_nonneg _)).trans
  rw [Nat.cast_mul, mul_assoc, mul_comm _ (wt w a : ℚ)]
  exact mul_le_mul_of_nonneg_left (h.at_quotient.trans h.total) (Nat.cast_nonneg _)

/-- The amount to subtract when the shorter sum is counted without
excluding the already chosen primes. The estimate works uniformly
for arbitrary finite supports, including one and two primes. -/
theorem Growth.correction (h : Growth w P N C H) (hp : Admissible good a) :
    (∑ p ∈ a, (through w P (N / rad a) {p} : ℚ)) * rad a ≤
      C * count w P N * ∑ p ∈ a, (w p : ℚ) / p := by
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro p hpa
  have hpos := Nat.pos_of_ne_zero (hp p hpa).1.ne_zero
  have hpq : 0 < (p : ℚ) := Nat.cast_pos.mpr hpos
  have h₀ : through w P (N / rad a) {p} ≤ w p * count w P (N / (rad a * p)) := by
    simpa only [wt,rad,prod_singleton,Nat.div_div_eq_div_mul] using
      upper (P := P) (N := N / rad a) w (a := {p}) (by simpa [rad] using hpos)
  rw [← mul_div_assoc, le_div_iff₀ hpq, mul_assoc]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ) |>.mpr h₀)
    (mul_nonneg (Nat.cast_nonneg _) hpq.le)).trans
  rw [Nat.cast_mul, mul_assoc, ← Nat.cast_mul, mul_comm _ (w p : ℚ)]
  exact mul_le_mul_of_nonneg_left (h.at_quotient.trans h.total) (Nat.cast_nonneg _)

set_option maxHeartbeats 600000 in
/-- A relative approximation to the joint numerator from just the
shorter summatory function. No lower bound for any prime event is used. -/
theorem Growth.joint (h : Growth w P N C H) (hp : Admissible good a) (ha : a ⊆ P)
    {δ : ℚ} (near : |(count w P (N / rad a) : ℚ) * rad a - count w P N| ≤
      δ * count w P N) :
    |(through w P N a : ℚ) * rad a - wt w a * (count w P N : ℚ)| ≤
      (δ + C * ∑ p ∈ a, (w p : ℚ) / p) * count w P N * wt w a := by
  have h₁ := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℚ) |>.mpr (upper (N := N) (P := P) w hp.pos)) (Nat.cast_nonneg (α := ℚ) (rad a))
  have h₂ := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℚ) |>.mpr (lower (N := N) w ha hp.pos)) (Nat.cast_nonneg (α := ℚ) (rad a))
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sum] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_right (h.correction hp) (Nat.cast_nonneg (α := ℚ) (wt w a))
  have h₄ := mul_le_mul_of_nonneg_right (abs_le.mp near).1 (Nat.cast_nonneg (α := ℚ) (wt w a))
  have h₅ := mul_le_mul_of_nonneg_right (abs_le.mp near).2 (Nat.cast_nonneg (α := ℚ) (wt w a))
  have h₆ : 0 ≤ (∑ p ∈ a, (through w P (N / rad a) {p} : ℚ)) * rad a * wt w a :=
    mul_nonneg (mul_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  exact abs_le.mpr ⟨by linarith only [h₂,h₃,h₄],by linarith only [h₁,h₃,h₅,h₆]⟩

#print axioms Growth.divisor
#print axioms Growth.joint

end Selmer.Conductors

#print axioms Selmer.Conductors.divides_iff
#print axioms Selmer.Conductors.split
#print axioms Selmer.Conductors.upper
#print axioms Selmer.Conductors.lower
