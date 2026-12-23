/-
Derived from OAI/NumberTheory/RankCircuits/Analytic/Zeta/PNT.lean
at OpenAI math 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
Modified for the prime-ideal sum with varying inertia degrees over totally
complex fields, without a normality assumption over the rationals.
See OpenAI-LICENSE.txt and OpenAI-SOURCE.txt.
-/
import MRField.ZetaPsi

noncomputable section

namespace MRField.ZetaPrime
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Zeta
open PNT Filter Real DirSeries
open scoped Topology

lemma primes_card (t : ℝ) : ((primesLE t).card : ℝ) ≤ exp t := by
  have h : (primesLE t).card ≤ (Finset.Ioc 0 ⌊exp t⌋₊).card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro p hp
    apply Finset.mem_Ioc.mpr
    exact ⟨p.property.pos, Nat.le_floor ((log_le_iff_le_exp
      (by exact_mod_cast p.property.pos)).mp (mem_primesLE.mp hp))⟩
  rw [Nat.card_Ioc, Nat.sub_zero] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (exp_pos t).le)

variable (K : Type*) [Field K] [NumberField K]

def single (t : ℝ) := ∑ p ∈ primesLE t, von K (p,1)

lemma single_sum (t : ℝ) :
    single K t = ∑ q ∈ through t with q.k = 1, von K q := by
  refine Finset.sum_bij (fun p _ ↦ (p,1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · simp [PP.y, PP.k, PP.p]
  · simp
  · rintro ⟨p,n⟩ h
    simp [PP.y, PP.k, PP.p] at h
    obtain rfl : n = 1 := h.2
    exact ⟨p, by simpa using h.1, rfl⟩



lemma von_sum_one {t : ℝ} (ht : 0 ≤ t) (p : Nat.Primes) (S : Finset PP)
    (h : ∀ q ∈ S, q.p = p ∧ q.y ≤ t) :
    ∑ q ∈ S, von K q ≤ d K * t := by
  have hp := logp_pos p
  have hc : S.card ≤ (Finset.Ioc 0 ⌊t/logp p⌋₊).card := by
    refine Finset.card_le_card_of_injOn PP.k ?_ ?_
    · intro q hq
      obtain ⟨rfl,hq'⟩ := h q hq
      exact Finset.mem_Ioc.mpr ⟨q.k_pos, Nat.le_floor ((le_div_iff₀ hp).mpr hq')⟩
    · exact fun q hq r hr e ↦ Prod.ext ((h q hq).1.trans (h r hr).1.symm) (Subtype.ext e)
  rw [Nat.card_Ioc, Nat.sub_zero] at hc
  have hn := (le_div_iff₀ hp).mp ((Nat.cast_le.mpr hc).trans
    (Nat.floor_le (div_nonneg ht hp.le)))
  refine (Finset.sum_le_card_nsmul _ _ (d K * logp p) (fun q hq ↦ ?_)).trans ?_
  · rw [von, (h q hq).1]
    exact mul_le_mul_of_nonneg_right (coeff_le K q) hp.le
  · rw [nsmul_eq_mul]
    cash [d_pos K]

lemma higher {t : ℝ} (ht : 0 ≤ t) : |psi K t - single K t| ≤ exp (t/2) * (d K * t) := by
  rw [psi, single_sum, ← Finset.sum_filter_add_sum_filter_not (through t) (fun q ↦ q.k = 1),
    add_sub_cancel_left, abs_of_nonneg (Finset.sum_nonneg (fun _ _ ↦ von_nonneg ..))]
  have hp : ∀ q ∈ (through t).filter (fun q ↦ ¬q.k = 1), q.p ∈ primesLE (t/2) := by
    simp only [Finset.mem_filter, mem_through, mem_primesLE]
    rintro q ⟨hq,hk⟩
    cash [q.k_pos, logp_pos q.p] unfold [PP.y]
  rw [← Finset.sum_fiberwise_of_maps_to hp]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun p _ ↦ von_sum_one K ht p _ ?_)).trans ?_
  · simp; aesop
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (primes_card _) (mul_nonneg (d_pos K).le ht)

end MRField.ZetaPrime
