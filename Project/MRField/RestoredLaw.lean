import MRField.RestoredCount
import MRField.Series

/-!
# Testing a quotient ramified at some of the available primes
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical
namespace Sites
open Finset Frobenius Real
open scoped BigOperators

open Prime.PIT Local IntermediateField Euler Sampling
open OAI.NumberTheory.RankCircuits.PNT ZetaPrime
variable {L : IntermediateField ℚ ℂ} [NumberField L]
  {G : Type} [Group G] [Fintype G] {ρ : GK L →* G} {R R' : Finset Nat.Primes}
  {N i j : ℕ} [NeZero N] {U Y u z D X κ : ℝ}

open Primes.Cells

theorem restored (d : Avoid L R) (e : Avoid L R') (hs : R ⊆ R')
    (h : Law (traceOf ρ e : Trial L G N R' u z → G) Y (width i) (rate N))
    (hr : (R'.card:ℝ) ≤ D^i) (hg : (Nat.card G : ℝ) ≤ D^i)
    (hU : U ≤ Y) (ha : Ample U (2*D^2) i) :
    Near (traceOf ρ d : Trial L G N R u z → G) (tolerance L i) := by
  intro B hb f hf
  let P := (traceOf ρ d : Trial L G N R u z → G)
  let Q := (traceOf ρ e : Trial L G N R' u z → G)
  let A := (Nat.card {w // Q w ∈ B} : ℝ)
  let Z := (Nat.card {w // P w ∈ B} : ℝ)
  have hp := rate_pos (N := N)
  have hh := h B hb f hf
  have hx : 0 < rate N * A := mul_pos hp hh.2.1
  have hs₁ := restore_counts (N := N) (u := u) (z := z) d e hs ρ B
  have hs₂ := restore_scaled (N := N) (u := u) (z := z) d e hs ρ B f hf
  have hA : (2*D^2)^i ≤ rate N * A := normalized_many h hU ha B hb
  have hd := allowance (L := L) hr hg hA
  have hb' : 0 < Z := pos_of_mul_pos_right
    (hx.trans_le (sub_nonneg.mp hs₁.1)) hp.le
  refine ⟨hb',?_⟩
  have hw := width_pos i
  have hl := scale_pos L
  have hc := recover_mean hx (by positivity : 0 ≤ scale L / (2:ℝ)^i)
    (by positivity : 0 ≤ 8*width i) (average_range B hb f hf) hs₂ hs₁ hd
  rw [mul_div_mul_left _ _ hp.ne',mul_div_mul_left _ _ hp.ne'] at hc
  exact hc hh.2.2

theorem Budget.restored (budget : Budget L N U X D i) (hu : 0 < U)
    (ha : Ample U (2*D^2) i) (d : Avoid L R) (hs : R ⊆ R')
    (hq : IsLocallyConstant ρ) (ho : Function.Surjective ρ) (he : ∀ g : G, g^N = 1)
    (hg : (Nat.card G : ℝ) ≤ D^i) (hQ : Quiet ρ R')
    (hr : (R'.card : ℝ) ≤ D^i) (hc : ∀ r ∈ R', (r.val:ℝ) ≤ max U (2*X)) (j : ℕ) :
    Near (traceOf ρ d : Trials L G N R U i j → G) (tolerance L i) := by
  have e : Avoid L R' := fun r hr => d r (mt (@hs _) hr)
  exact Sites.restored d e hs (budget.apply hq ho he hg e hQ hr hc j)
    hr hg (lower hu i j) ha

open scoped Topology

theorem tolerance_zero {I : ℕ → ℕ} (hI : Tendsto I atTop atTop) :
    Tendsto (fun d => tolerance L (I d)) atTop (𝓝 0) := by
  have h := inverse_decay.comp hI
  simpa only [tolerance,width,div_eq_mul_inv,Function.comp_apply,zero_pow (by decide : 3 ≠ 0),
    mul_zero,add_zero] using (((h.pow 3).const_mul 8).add (h.const_mul (scale L)))

end Sites
end MRField
#print axioms MRField.Sites.Budget.restored
#print axioms MRField.Sites.tolerance_zero
