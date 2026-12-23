import MRField.Band

/-!
# Chebyshev lower bound for full local choices outside any finite set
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
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {S D : Finset (FinPlace K)}

def Full (S D : Finset (FinPlace K)) (X : ℝ) : Prop :=
  ∀ v ∉ S, q v ≤ X → v ∈ D

theorem Full.mono {X Y : ℝ} (h : Full S D X) (hy : Y ≤ X) : Full S D Y :=
  fun v hv hq => h v hv (hq.trans hy)

def term (n : ℕ) (v : FinPlace K) := bonus n v * log (q v)

theorem term_nn (n : ℕ) (v : FinPlace K) : 0 ≤ term n v :=
  mul_nonneg (bonus_bounds n v).1 (log_nonneg (large _).le)

theorem fiber (hn : n ≠ 0) {m : ℕ} (hm : 512 ≤ m) (hnm : n ≤ m/16)
    (hs : ∀ v ∈ S, v.resPrime.val ≤ m/16) (hd : Full S D m)
    {p : Nat.Primes} (hp : p ∈ band m) :
    log m * ((ones (CyclotomicField n K) p).card : ℝ) ≤
    (2 * degree (CyclotomicField n K)) *
      ∑ v ∈ Euler.below q D m with v.resPrime = p, term n v := by
  let L := CyclotomicField n K
  have hd' := degree_pos L
  by_cases h : (ones L p).Nonempty
  · obtain ⟨hu,hl⟩ := in_band.mp hp
    obtain ⟨v,hv,hq,he⟩ := plentiful K hn (hnm.trans_lt hl) h
    have hv' : v ∉ S := fun h => hl.not_ge (by simpa [hv] using hs v h)
    have hqy : q v ≤ (m:ℝ) := hq.trans_le (Nat.cast_le.mpr hu)
    have hm' : 0 < ((m/16 : ℕ):ℝ) := by exact_mod_cast (show 0 < m/16 by omega)
    have hlog := (log_half m hm).trans (mul_le_mul_of_nonneg_left
      (log_le_log hm' (Nat.cast_le.mpr hl.le)) (by norm_num : (0:ℝ) ≤ 2))
    have h₁ : log m ≤ 2 * term n v := by simpa [term,hq,he] using hlog
    have : Fact p.val.Prime := ⟨p.property⟩
    have h₂ : ((ones L p).card : ℝ) ≤ degree L :=
      Nat.cast_le.mpr ((card_filter_le _ _).trans (card_pPlaces_le L p.val))
    have h₃ := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (term_nn _ _))
    refine le_trans (h₃.trans_eq (show 2 * term n v * degree L = 2 * degree L * term n v
      from by ring)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact single_le_sum (fun i _ => term_nn n i)
      (mem_filter.mpr ⟨Euler.mem_below.mpr ⟨hd _ hv' hqy,hqy⟩,hv⟩)
  · have he : ones L p = ∅ := not_nonempty_iff_eq_empty.mp h
    rw [he,card_empty,Nat.cast_zero,mul_zero]
    exact mul_nonneg (by have := degree_pos (CyclotomicField n K); positivity)
      (sum_nonneg fun v _ => term_nn n v)

theorem bound_nat (hn : n ≠ 0) (S : Finset (FinPlace K)) :
    ∀ᶠ m : ℕ in atTop, ∀ D, Full S D m →
      (m:ℝ)/2 ≤ 2 * degree (CyclotomicField n K) * Euler.theta q (bonus n) D m := by
  let L := CyclotomicField n K
  filter_upwards [band_bound L,smaller.eventually (eventually_ge_atTop n),
    smaller.eventually (eventually_ge_atTop (S.sup fun v => v.resPrime.val)),
    eventually_ge_atTop 512] with m hl hm hs hm' D hd
  have hS : ∀ v ∈ S, v.resPrime.val ≤ m/16 :=
    fun v hv => (Finset.le_sup (f := fun v : FinPlace K => v.resPrime.val) hv).trans hs
  let B := Euler.below q D (m:ℝ)
  have hsum : (∑ p ∈ band m, ∑ v ∈ B with v.resPrime = p, term n v) ≤
      Euler.theta q (bonus n) D m := by
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v _ _ => term_nn n v)
  rw [mul_sum] at hl
  refine hl.trans ((sum_le_sum (fun p hp => fiber hn hm' hm hS hd hp)).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hsum (by have := degree_pos (CyclotomicField n K); positivity)

theorem supply (hn : n ≠ 0) (S : Finset (FinPlace K)) :
    ∃ c x : ℝ, 0 < c ∧ ∀ y ≥ x, ∀ D, Full S D y →
      c * y ≤ Euler.theta q (bonus n) D y := by
  let d := degree (CyclotomicField n K)
  have hp : 0 < d := degree_pos _
  obtain ⟨N,hN⟩ := eventually_atTop.1 (bound_nat hn S)
  refine ⟨1 / (8 * d),max 2 N,by positivity,?_⟩
  intro y hy D hD
  obtain ⟨hy',hy''⟩ := max_le_iff.mp hy
  have hfloor : (⌊y⌋₊:ℝ) ≤ y := Nat.floor_le (by linarith)
  have h := hN ⌊y⌋₊ (Nat.le_floor hy'') D (hD.mono hfloor)
  have he : Euler.theta q (bonus n) D (⌊y⌋₊:ℝ) ≤ Euler.theta q (bonus n) D y :=
    sum_le_sum_of_subset_of_nonneg
      (fun _ hv => Euler.mem_below.mpr ⟨(Euler.mem_below.mp hv).1,
        (Euler.mem_below.mp hv).2.trans hfloor⟩) (fun v _ _ => term_nn n v)
  have e := h.trans (mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * d by positivity))
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  change (⌊y⌋₊:ℝ) / 2 ≤ 2 * d * _ at e
  linarith [Nat.lt_floor_add_one y]

end Primes
end MRField
#print axioms MRField.Primes.supply
