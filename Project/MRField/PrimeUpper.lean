import MRField.Cutoff
import MRField.Cheb
import Mathlib.NumberTheory.Chebyshev
import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.Transcendence.Arith.Place.Below

/-!
# A Chebyshev upper bound over a number field
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Primes
open Finset Real
variable {K : Type} [Field K] [NumberField K]

def q (v : FinPlace K) : ℝ := v.asIdeal.absNorm
theorem large (v : FinPlace K) : 1 < q v := by
  unfold q
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v : 1 < v.asIdeal.absNorm)

def degree (K : Type) [Field K] [NumberField K] : ℝ := Module.finrank ℚ K
theorem degree_pos (K : Type) [Field K] [NumberField K] : 0 < degree K := by
  unfold degree
  exact_mod_cast Module.finrank_pos

theorem q_base (v : FinPlace K) : (v.resPrime.val : ℝ) ≤ q v := by
  unfold q
  rw [v.absNorm_eq]
  exact_mod_cast Nat.le_self_pow v.f_pos.ne' _

theorem log_q (v : FinPlace K) :
    log (q v) ≤ degree K * log v.resPrime.val := by
  have h : v.f ≤ Module.finrank ℚ K :=
    (Nat.le_mul_of_pos_left _ v.e_pos).trans v.place.deg_le_finrank
  rw [q,v.absNorm_eq,Nat.cast_pow,log_pow]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
    (log_nonneg (by exact_mod_cast v.resPrime.property.one_lt.le))

def constant (K : Type) [Field K] [NumberField K] (M : ℝ) :=
  degree K * (M * degree K) * log 4

theorem upper {M : ℝ} (hm : 0 < M) (w : FinPlace K → ℝ) (D : Finset (FinPlace K))
    (hw : ∀ v ∈ D, 0 ≤ w v) (hmv : ∀ v ∈ D, w v ≤ M) :
    Euler.Upper q w D (constant K M) := by
  have hk := degree_pos K
  refine ⟨large,hw,by unfold constant; positivity,fun X hx => ?_⟩
  have h : ∀ v ∈ Euler.below q D X, v.resPrime.val ∈ Nat.primesLE ⌊X⌋₊ := by
    intro v hv
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor ((q_base v).trans (Euler.mem_below.mp hv).2)),
      v.resPrime.property⟩
  refine le_trans (b := degree K * (M * degree K) * Chebyshev.theta X) ?_ ?_
  · rw [Chebyshev.theta_eq_sum_primesLE,mul_sum,Euler.theta,← sum_fiberwise_of_maps_to h]
    apply sum_le_sum
    intro p hp
    have hp' := (Nat.mem_primesLE.mp hp).2
    have : Fact p.Prime := ⟨hp'⟩
    let V := (Euler.below q D X).filter fun v => v.resPrime.val = p
    have hs : V ⊆ pPlaces K p := fun _ h => mem_pPlaces.mpr (mem_filter.mp h).2
    have hc : (V.card : ℝ) ≤ degree K :=
      Nat.cast_le.mpr ((card_le_card hs).trans (card_pPlaces_le K p))
    refine le_trans (b := ∑ _ ∈ V, M * degree K * log p) ?_ ?_
    · apply sum_le_sum
      intro v hv
      obtain ⟨hd,e⟩ := mem_filter.mp hv
      rw [mul_assoc,← e]
      exact mul_le_mul (hmv v (Euler.mem_below.mp hd).1) (log_q v)
        (log_nonneg (large _).le) hm.le
    · rw [sum_const,nsmul_eq_mul,mul_assoc (degree K)]
      have hlog : 0 ≤ log (p:ℝ) := log_nonneg (by exact_mod_cast hp'.one_lt.le)
      exact mul_le_mul_of_nonneg_right hc (by positivity)
  · rw [constant,mul_assoc _ (log 4)]
    exact mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hx.le) (by positivity)

end Primes
end MRField
#print axioms MRField.Primes.upper
