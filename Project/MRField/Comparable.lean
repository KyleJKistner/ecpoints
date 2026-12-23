import MRField.Enlargement

/-!
# Two equivalent notions of negligible events
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : Type} [Field L] [NumberField L]
  {S : Finset (FinPlace (Arch.number k))} {n : ℕ} [NeZero n]
  {p m : ℕ} [hp : Fact p.Prime]

theorem compare {u v r d e : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hd : ∀ᶠ x in atTop, 0 < d x)
    (hl : ∀ x, v x ≤ u x) (hh : ∀ x, u x ≤ v x + r x)
    (he : ∀ x, d x ≤ e x)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, e x ≤ C*d x ∧ r x ≤ ε*d x) :
    Tendsto (fun x => u x / d x) atTop (𝓝 0) ↔ Tendsto (fun x => v x / e x) atTop (𝓝 0) := by
  constructor
  · intro t
    apply squeeze_zero' _ _ t
    · filter_upwards [hd] with x hx
      exact div_nonneg (hv _) (hx.le.trans (he x))
    filter_upwards [hd] with x hx
    exact div_le_div₀ (hu x) (hl x) hx (he x)
  · intro t
    refine tendsto_order.mpr ⟨fun b hb => ?_,fun ε hε => ?_⟩
    · filter_upwards [hd] with x hx
      exact hb.trans_le (div_nonneg (hu _) hx.le)
    filter_upwards [hd,h (ε/2) (half_pos hε),
        t.eventually (gt_mem_nhds (show 0 < ε/2/C by positivity))] with x hx hx' ht
    have hl := (div_lt_iff₀ (hx.trans_le (he x))).mp ht
    have ht' := hl.trans_le (mul_le_mul_of_nonneg_left hx'.1 (by positivity))
    rw [← mul_assoc,div_mul_cancel₀ _ hC.ne'] at ht'
    rw [div_lt_iff₀ hx]
    linarith [hh x,hx'.2]

def skip (f : Arch.number k →+* L) (S : Finset (FinPlace (Arch.number k)))
    (n : ℕ) [NeZero n] (B : ℕ) (H a b : ℝ) (J x : ℕ) :=
  rejected f S n (2*x) H a b J (Euler.depth H ((x:ℝ)/B))

def frequency (f : Arch.number k →+* L) (s : Section S n) (P : Character k → Prop)
    (B : ℕ) (H a b : ℝ) (J x : ℕ) : ℝ :=
  ((kept s P x (skip f S n B H a b J x)).ncard : ℝ) / (samples S n (2*x)).ncard

theorem comparable (f : Arch.number k →+* L) {ζ : L} (hz : IsPrimitiveRoot ζ (p^(m+1)))
    (hs : Regular (p^(m+1)) S) :
    ∃ (B : ℕ) (H a b : ℝ), 0 < B ∧ 2 ≤ H ∧ 0 < a ∧ 0 < b ∧
      ∀ (J : ℕ), 0 < J → ∀ (s : Section S (p^(m+1))) (P : Character k → Prop),
        Tendsto (fun x => fraction (marks k (p^(m+1)) x) P) atTop (𝓝 0) ↔
        Tendsto (frequency f s P B H a b J) atTop (𝓝 0) := by
  obtain ⟨B,C,H,a,b,hB,hC,hH,ha,hb,h⟩ := dominated f hz hs
  refine ⟨B,H,a,b,hB,hH,ha,hb,fun J hj s P => ?_⟩
  unfold fraction frequency
  refine compare (r := fun x => ((skip f S (p^(m+1)) B H a b J x).ncard : ℝ))
    (C := C*2) (by positivity) (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) ?_
    (fun x => Nat.cast_le.mpr (lower s P x _)) ?_
    (fun x => Nat.cast_le.mpr (sufficient s hs x)) ?_
  · filter_upwards [(separation k hp.out m).full] with x hx
    exact Nat.cast_pos.mpr ((Set.ncard_pos (marks_finite k x (NeZero.ne _))).mpr hx)
  · intro x
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (upper s hs P x ((samples_finite S _ (2*x)).sep _))
  · intro ε hε
    filter_upwards [at_most_twice k p m,h J hj _ (half_pos hε)] with x hx hx'
    constructor
    · rw [mul_assoc]
      exact hx'.1.trans (mul_le_mul_of_nonneg_left hx hC.le)
    · refine hx'.2.trans ((mul_le_mul_of_nonneg_left hx (half_pos hε).le).trans_eq ?_)
      ring

end Sampling
end MRField
#print axioms MRField.Sampling.comparable
