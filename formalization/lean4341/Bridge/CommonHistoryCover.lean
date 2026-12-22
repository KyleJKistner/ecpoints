import Bridge.CommonHistoryAbsorb

/-!
# Logarithmic cost of deleting all primes already exposed
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.TrialBudget
open Finset
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic

open ECPoints.PowerLocal ECPoints.Exclusion
open Filter Topology
open scoped Topology


variable (S : Finset Nat.Primes)

def charge : ℝ := S.card + 2/(Real.log 2)

theorem charge_pos : 0 ≤ charge S :=
  add_nonneg (Nat.cast_nonneg _) (div_nonneg (by norm_num) (Real.log_pos (by norm_num)).le)

theorem exposed {X : ℝ} (hx : 1 ≤ Real.log X)
    (avoid : Finset Nat.Primes) {P : ℕ} (pos : 0 < P) (cap : (P : ℝ) ≤ X ^ 2)
    (cover : ∀ v ∈ avoid, v ∈ S ∨ v.val ∣ P) :
    (avoid.card:ℝ) ≤ charge S * Real.log X := by
  let V := avoid \ S
  have hv : V.card ≤ P.primeFactors.card := by
    apply Finset.card_le_card_of_injOn (fun q : Nat.Primes => q.val)
    · intro q hq
      obtain ⟨hq,h⟩ := Finset.mem_sdiff.mp hq
      exact Nat.mem_primeFactors.mpr ⟨q.property,(cover q hq).resolve_left h,pos.ne'⟩
    · exact fun _ _ _ _ h => Subtype.ext h
  have bound : 2 ^ V.card ≤ P :=
    calc
      _ ≤ 2 ^ P.primeFactors.card := Nat.pow_le_pow_right (by decide) hv
      _ = ∏ _ ∈ P.primeFactors, 2 := (Finset.prod_const _).symm
      _ ≤ ∏ q ∈ P.primeFactors, q :=
        Finset.prod_le_prod fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le
      _ ≤ P := Nat.le_of_dvd pos (Nat.prod_primeFactors_dvd P)


  have h : (2:ℝ) ^ V.card ≤ X ^ 2 := (by exact_mod_cast bound : (2:ℝ)^V.card ≤ (P:ℝ)).trans cap
  have e := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat] at e
  have hl : (V.card:ℝ) ≤ 2 / Real.log 2 * Real.log X := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    exact e
  have hs : avoid ⊆ S ∪ V := by
    intro q hq
    by_cases h : q ∈ S
    · exact Finset.mem_union_left _ h
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hq,h⟩)
  have hh := Nat.cast_le (α := ℝ) |>.mpr ((Finset.card_le_card hs).trans (Finset.card_union_le _ _))
  rw [Nat.cast_add] at hh
  unfold charge
  rw [add_mul]
  exact hh.trans (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) hx) hl)

#print axioms exposed

end ECPoints.Conductor.HaarFinite.TrialBudget
