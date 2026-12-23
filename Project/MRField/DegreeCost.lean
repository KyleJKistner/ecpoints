import MRField.HighDegree

/-!
# Negligible weight of high-degree sites in the movable range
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

open Euler
variable {U δ X T A H : ℝ} {i J : ℕ}

theorem above_square (hh : 2 ≤ H) (hj : 0 < J) :
    ∀ᶠ i : ℕ in atTop, 1 ≤ width i^2 * edge H (i/J) := by
  have hl := log_pos one_lt_two
  have hh' : 0 < H := by linarith
  filter_upwards [Budget.slope_limit hh hj (6*log 2) (by positivity)] with i hi
  rw [← log_le_log_iff zero_lt_one (by unfold width edge; positivity),
    log_one,log_mul (by unfold width; positivity) (by unfold edge; positivity),
    log_pow,width,log_pow,log_inv,log_pow]
  push_cast
  linarith

def degreeCost (K : Type) [Field K] [NumberField K] (n : ℕ) (T U H : ℝ) :=
  T * n * degree K * 3 * U * (2 * log H)^2

theorem higher_cost (b : Control q (w n) D X T A U) (hw : ∀ v ∈ D, w n v ≤ n)
    (hh : 2 ≤ H) (hD : ∀ v ∈ D, q v ≤ T*X) (hx : X ≤ edge H (i+1))
    (ht : T ≤ X) (hl : 1 ≤ log X) (hu : 1 ≤ width i^2 * edge H (i/J)) :
    event q (w n) D (T*X) (hits (higher (edge H (i/J)))) ≤
      degreeCost K n T U H * ((2:ℝ)^i)⁻¹ * mass q (w n) D X := by
  have hX := zero_lt_one.trans b.large
  have hT := zero_lt_one.trans_le b.scale
  have hK := degree_pos K
  have hU := b.pos
  have hL := log_pos b.large
  have hH := log_pos (one_lt_two.trans_le hh)
  have hδ := width_pos i
  have h₁ := high_sum (b.large.le.trans b.le) hD hw hδ hu
  have h₂ := log_cap hX hx
  have h₃ : 1 + log (T*X) ≤ 3*log X := by
    rw [log_mul hT.ne' hX.ne']
    linarith [log_le_log hT ht]
  have hm := mass_nonneg b.upper.nonneg q X
  have h₄ := b.upper.harm_pos
  apply (hit_estimate b.upper (hX.le.trans b.le) _).trans
  calc
    _ ≤ T*X*(n*width i*(degree K * (3*log X))*Euler.harmonic q (w n) D) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (h₁.trans (by gcongr)) h₄.le) (mul_pos hT hX).le
    _ = (T*n*width i*degree K*3*log X) * (X * Euler.harmonic q (w n) D) := by ring
    _ ≤ (T*n*width i*degree K*3*log X) * (U * (mass q (w n) D X * log X)) :=
      mul_le_mul_of_nonneg_left b.estimate (by positivity)
    _ = (T*n*degree K*3*U*width i*mass q (w n) D X) * (log X)^2 := by ring
    _ ≤ (T*n*degree K*3*U*width i*mass q (w n) D X) * (2*log H*2^i)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le h₂ 2) (by positivity)
    _ = _ := by
      unfold degreeCost width
      field_simp

theorem high_negligible [NeZero n] (hn : 1 < n) (hs : Ray.Regular n S) (ht : 1 ≤ T)
    (hh : 2 ≤ H) (hj : 0 < J) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ D : Finset (FinPlace K),
      Disjoint D S → Full S D X → (∀ v ∈ D, q v ≤ T*X) →
      Euler.size ((words q (Ray.Letter n) D (T*X)).filter (fun x =>
        hits (higher (edge H (depth H X/J))) x.1)) ≤ ε * mass q (w n) D X := by
  have hh' := one_lt_two.trans_le hh
  obtain ⟨U,hu,hU⟩ := controls hn hs ht
  let C := degreeCost K n T U H
  have ht' := (inverse_decay.const_mul C).comp (depth_tendsto hh')
  rw [mul_zero] at ht'
  filter_upwards [hU,eventually_ge_atTop T,ht'.eventually (gt_mem_nhds he),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (depth_tendsto hh').eventually (above_square hh hj)] with X h hx hε hl hi D hd hf hD
  have b := h D hd hf hD
  have up (v) (hv : v ∈ D) := w_le (NeZero.ne n) v (hs.tame v (disjoint_left.mp hd hv))
  rw [word_event _ _ _ (w := w n) (fun v _ => Ray.letters v)]
  exact (higher_cost b up hh hD (depth_lt hh' X).le hx hl hi).trans
    (mul_le_mul_of_nonneg_right (le_of_lt hε) (mass_nonneg b.upper.nonneg _ _))

end Primes
end MRField
#print axioms MRField.Primes.high_negligible
