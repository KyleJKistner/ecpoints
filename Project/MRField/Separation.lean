import MRField.Advantage
import MRField.Question

/-!
# The conductor estimate on actual marked cyclic extensions

In particular there is no fixed-subfield hypothesis on the rank
criterion for Question A.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

open scoped Topology
variable (k : Type) [Field k] [NumberField k]

theorem all_count (n X : ℕ) :
    Primes.total (Arch.number k) n X = ((allMarks k n X).ncard : ℝ) := by
  have eq : Primes.characters (Arch.number k) n X = Arch.idele k '' allMarks k n X := by
    ext ψ
    obtain ⟨χ,rfl⟩ := (Arch.idele k).surjective ψ
    simp only [Set.mem_image,(Arch.idele k).injective.eq_iff,exists_eq_right]
    change ((Arch.idele k χ)^n = 1 ∧ _) ↔ χ^n = 1 ∧ _
    rw [← map_pow, map_eq_one_iff _ (Arch.idele k).injective]
    rfl
  rw [Primes.total,eq,Set.ncard_image_of_injective _ (Arch.idele k).injective]

theorem count_pos {d : ℕ} (hd : d ≠ 0) {X : ℕ} (hX : 1 ≤ X) :
    0 < ((allMarks k d X).ncard : ℝ) := by
  rw [Nat.cast_pos,Set.ncard_pos (all_finite k X hd)]
  exact ⟨1,one_pow _,by rwa [Character.cost,map_one,Cond.size_one]⟩

variable {p m : ℕ} (hp : p.Prime)
include hp

theorem split_count (m X : ℕ) :
    (marks k (p^(m+1)) X).ncard + (allMarks k (p^m) X).ncard =
      (allMarks k (p^(m+1)) X).ncard := by
  have hs : allMarks k (p^m) X ⊆ allMarks k (p^(m+1)) X := by
    rintro χ ⟨h,hx⟩
    exact ⟨by rw [pow_succ,pow_mul,h,one_pow],hx⟩
  have he : marks k (p^(m+1)) X = allMarks k (p^(m+1)) X \ allMarks k (p^m) X := by
    ext χ
    constructor
    · rintro ⟨h,hx⟩
      refine ⟨marks_sub k _ ⟨h,hx⟩,fun hm => ?_⟩
      have hd := orderOf_dvd_of_pow_eq_one hm.1
      rw [h] at hd
      exact (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self m)).not_ge
        (Nat.le_of_dvd (pow_pos hp.pos _) hd)
    · rintro ⟨⟨h,hx⟩,ne⟩
      obtain ⟨i,hi,e⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one h)
      rcases hi.eq_or_lt with rfl | hi
      · exact ⟨e,hx⟩
      exact (ne ⟨orderOf_dvd_iff_pow_eq_one.mp (e.symm ▸
        pow_dvd_pow _ (Nat.le_of_lt_succ hi)),hx⟩).elim
  rw [he]
  exact Set.ncard_sdiff_add_ncard_of_subset hs (all_finite k _ (pow_ne_zero _ hp.ne_zero))

theorem advantage (m : ℕ) {C : ℕ} (hc : 0 < C) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ X : ℕ in atTop, r * (allMarks k (p^m) (X*C)).ncard ≤
      ((marks k (p^(m+1)) X).ncard : ℝ) := by
  have lt : p^m < p^(m+1) := pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self m)
  have h := Primes.advantage (Arch.number k) (pow_dvd_pow p (Nat.le_succ _)) lt hc
    (show 0 < r+1 by positivity)
  filter_upwards [h] with X hX
  rw [all_count,all_count,← split_count k hp,Nat.cast_add] at hX
  have hs : allMarks k (p^m) X ⊆ allMarks k (p^m) (X*C) :=
    fun _ h => ⟨h.1,h.2.trans (Nat.le_mul_of_pos_right _ hc)⟩
  have hle := Nat.cast_le (α := ℝ) |>.mpr
    (Set.ncard_le_ncard hs (all_finite k _ (pow_ne_zero _ hp.ne_zero)))
  linarith

theorem separation (m : ℕ) : Separation k p m := by
  have hfull : ∀ᶠ X : ℕ in atTop, 0 < ((marks k (p^(m+1)) X).ncard : ℝ) := by
    filter_upwards [advantage k hp m (C := 1) one_pos (r := 1) one_pos,
      eventually_ge_atTop 1] with X hX h
    rw [mul_one,one_mul] at hX
    exact (count_pos k (pow_ne_zero _ hp.ne_zero) h).trans_le hX
  constructor
  · filter_upwards [hfull] with X h
    exact (Set.ncard_pos (marks_finite k X (pow_ne_zero _ hp.ne_zero))).mp (Nat.cast_pos.mp h)
  intro C hc
  refine tendsto_order.mpr ⟨fun l hl => Eventually.of_forall fun X =>
    hl.trans_le (by positivity), fun ε hε => ?_⟩
  filter_upwards [hfull,advantage k hp m hc (show 0 < 2/ε by positivity)] with X hx h
  rw [div_lt_iff₀ hx]
  rw [div_mul_eq_mul_div,div_le_iff₀ hε] at h
  nlinarith [mul_pos hε hx]

end MRField
#print axioms MRField.separation
