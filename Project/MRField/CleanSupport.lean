import MRField.Spacing
import MRField.Widths
import MRField.Uniform

/-!
# Removing simultaneous occupation of short intervals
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

variable {T H X A U : ℝ} {i : ℕ}

theorem controls (hn : 1 < n) (hs : Ray.Regular n S) (ht : 1 ≤ T) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ X : ℝ in atTop, ∀ D : Finset (FinPlace K),
      Disjoint D S → Full S D X → (∀ v ∈ D, q v ≤ T*X) →
      Euler.Control q (w n) D X T (constant K n) U := by
  have h₀ := zero_lt_one.trans hn
  have hr : (0:ℝ) < n := Nat.cast_pos.mpr h₀
  have ha : 0 < constant K n := by
    have := degree_pos K
    unfold constant
    positivity
  obtain ⟨c,z,hc,low⟩ := supply h₀.ne' S
  obtain ⟨U,hu,hU⟩ := Euler.controls (q (K := K)) (w n) ha hc ht z
  refine ⟨U,hu,?_⟩
  filter_upwards [hU] with X h D hd hf hD
  have tame (v) (hv : v ∈ D) := hs.tame v (disjoint_left.mp hd hv)
  have g (v) (hv : v ∈ D) : bonus n v ≤ w n v :=
    (le_add_of_nonneg_left (w_nonneg 1 _)).trans (w_gain (one_dvd n) hn v (tame v hv))
  exact h D (upper hr _ _ (fun v _ => w_nonneg n v) (fun v hv => w_le h₀.ne' v (tame v hv)))
    hD (fun y hy hy' => (low y hy D (hf.mono hy')).trans
      (Euler.theta_compare (fun v => (large v).le) g y))

open Euler

def pairCost (K : Type) [Field K] [NumberField K] (n : ℕ) (A T U H : ℝ) :=
  (2*n*degree K)*T*U * (Upper.baseline A H + 6*Euler.slope A) * (2 * log H)

theorem pair_cost (b : Control q (w n) D X T A U) (hw : ∀ v ∈ D, w n v ≤ n)
    (hh : 2 ≤ H) (hD : ∀ v ∈ D, q v ≤ edge H (i+2)) (hx : X ≤ edge H (i+1)) :
    event q (w n) D (T*X) (PairEvent (near (width i))) ≤
      pairCost K n A T U H * ((2:ℝ)^i)⁻¹ * mass q (w n) D X := by
  let R := Upper.baseline A H + 6*Euler.slope A
  have ha := b.upper.pos
  have ht := zero_lt_one.trans_le b.scale
  have hu := b.pos
  have hK := degree_pos K
  have hp := one_lt_two.trans_le hh
  have hH := zero_lt_one.trans hp
  have hr : 0 < R := by unfold R Upper.baseline Euler.slope; positivity
  have hm := mass_nonneg b.upper.nonneg q X
  have hX := zero_lt_one.trans b.large
  have hr' := reciprocal_nonneg b.upper
  have h₁ := sum_cap b.upper two hh hD
  have h₂ := log_cap hX hx
  have h₃ := close_pairs b.upper (hX.le.trans b.le) (width_pos i).le (Nat.cast_nonneg n) hw
  have h₄ := mul_le_mul h₁ h₂ (log_pos b.large).le
    (by positivity : 0 ≤ R * (2:ℝ)^i)
  apply h₃.trans
  calc
    _ = ((2*n*degree K)*T * width i) * reciprocal q (w n) D *
          (X * harmonic q (w n) D) := by ring
    _ ≤ ((2*n*degree K)*T * width i) * reciprocal q (w n) D *
          (U * (mass q (w n) D X * log X)) :=
      mul_le_mul_of_nonneg_left b.estimate (by have := width_pos i; positivity)
    _ = ((2*n*degree K)*T*U * width i * mass q (w n) D X) *
          (reciprocal q (w n) D * log X) := by ring
    _ ≤ ((2*n*degree K)*T*U * width i * mass q (w n) D X) *
          (R*(2:ℝ)^i * (2 * log H * (2:ℝ)^i)) :=
      mul_le_mul_of_nonneg_left h₄ (by have := width_pos i; positivity)
    _ = _ := by
      unfold pairCost R width
      field_simp

theorem clean [NeZero n] (hn : 1 < n) (hs : Ray.Regular n S) (ht : 1 ≤ T)
    (hh : 2 ≤ H) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ D : Finset (FinPlace K),
      Disjoint D S → Full S D X → (∀ v ∈ D, q v ≤ T*X) →
      Euler.size ((words q (Ray.Letter n) D (T*X)).filter (fun x =>
        PairEvent (near (width (depth H X))) x.1)) ≤ ε * mass q (w n) D X := by
  have hh' := one_lt_two.trans_le hh
  obtain ⟨U,hu,hU⟩ := controls hn hs ht
  let C := pairCost K n (constant K n) T U H
  have ht' := (inverse_decay.const_mul C).comp (depth_tendsto hh')
  rw [mul_zero] at ht'
  filter_upwards [hU,eventually_ge_atTop T,ht'.eventually (gt_mem_nhds he)]
    with X h hx hε D hd hf hD
  have b := h D hd hf hD
  have hx' := (depth_lt hh' X).le
  have hcap (v) (hv : v ∈ D) : q v ≤ edge H (depth H X + 2) := by
    rw [edge_sq,sq]
    exact (hD v hv).trans (mul_le_mul (hx.trans hx') hx'
      (zero_lt_one.trans b.large).le ((zero_lt_one.trans_le ht).le.trans (hx.trans hx')))
  have up (v) (hv : v ∈ D) := w_le (NeZero.ne n) v (hs.tame v (disjoint_left.mp hd hv))
  rw [word_event _ _ _ (w := w n) (fun v _ => Ray.letters v)]
  exact (pair_cost b up hh hcap hx').trans (mul_le_mul_of_nonneg_right
    (le_of_lt hε) (mass_nonneg b.upper.nonneg _ _))

end Primes
end MRField
#print axioms MRField.Primes.clean
