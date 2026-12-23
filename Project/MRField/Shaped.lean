import MRField.CleanSupport
import MRField.Space

/-!
# Typical packets with no near pair of sufficiently large places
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

open Euler Ray

variable {p m : ℕ} [hp : Fact p.Prime] {T : ℝ}

def Shape (f : K →+* L) (D : Finset (FinPlace K)) (H a b : ℝ) (J i : ℕ)
    (x : Packet n K) : Prop :=
  Typical q (preferred n f) D H a b J i x ∧ ¬ PairEvent (near (width i)) x.1

private theorem both {V : Type} {L : V → Type} (s : Finset (Word L)) (P Q R : Word L → Prop)
    [DecidablePred R] (h : ∀ x, R x → (P x → Q x))
    [DecidablePred (fun x => ¬ P x)] [DecidablePred Q] :
    size (s.filter R) ≤
      size (s.filter (fun x => ¬ P x)) + size (s.filter Q) := by
  apply le_trans (size_mono _) (size_union _ _)
  intro x hx
  specialize h x
  simp only [mem_filter,mem_union] at *
  tauto

theorem shapes (f : K →+* L) {ζ : L} (hz : IsPrimitiveRoot ζ (p^(m+1)))
    (hs : Regular (p^(m+1)) S) (ht : 1 ≤ T) :
    ∃ H a b : ℝ, 2 ≤ H ∧ 0 < a ∧ 0 < b ∧
      ∀ J : ℕ, 0 < J → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ D : Finset (FinPlace K), Disjoint D S → Full S D X → (∀ v ∈ D, q v ≤ T*X) →
      size ((words q (Letter (p^(m+1))) D (T*X)).filter (fun x =>
        ¬ Shape f D H a b J (depth H X) x)) ≤ ε * mass q (w (p^(m+1))) D X := by
  obtain ⟨H,a,b,hh,ha,hb,h⟩ := uniform f hz hs ht
  refine ⟨H,a,b,hh,ha,hb,fun J hj ε he => ?_⟩
  have hn : 1 < p^(m+1) := one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero m)
  filter_upwards [h J hj _ (half_pos he), clean hn hs ht hh (half_pos he)]
    with X hX hY D hd hf hD
  specialize hX D hd hf hD
  specialize hY D hd hf hD
  refine (both _ (Typical q (preferred (p^(m+1)) f) D H a b J (depth H X))
    (fun x => PairEvent (near (width (depth H X))) x.1)
    (fun x => ¬ Shape f D H a b J (depth H X) x)
    (fun x h hp => Classical.byContradiction fun hq => h ⟨hp,hq⟩)).trans ((add_le_add hX hY).trans_eq ?_)
  ring

theorem scaled_domain (S : Finset (FinPlace K)) {X : ℝ} (hx : 0 ≤ X) (ht : 1 ≤ T) :
    Disjoint (domain S (T*X)) S ∧ Full S (domain S (T*X)) X ∧
      (∀ v ∈ domain S (T*X), q v ≤ T*X) := by
  have he : X ≤ T * X := le_mul_of_one_le_left hx ht
  exact ⟨out S _,(full S (hx.trans he)).mono he,fun _ hv => ((mem_domain (hx.trans he)).mp hv).1⟩

theorem sample_comparison [NeZero n] (hn : 1 < n) (hs : Regular n S) (ht : 1 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ((samples S n (T*X)).ncard : ℝ) ≤ C *
        ((allowed S n).ncard * mass q (w n) (domain S (T*X)) X) := by
  obtain ⟨U,hu,hU⟩ := controls hn hs ht
  have ha : 0 < constant K n := by
    have := degree_pos K
    have := zero_lt_one.trans hn
    unfold constant
    positivity
  have ht' := zero_lt_one.trans_le ht
  refine ⟨(constant K n + 1)*T*U, by positivity, ?_⟩
  filter_upwards [hU,eventually_ge_atTop 0] with X hX hx
  obtain ⟨hd,hf,h⟩ := scaled_domain S hx ht
  have u := hX _ hd hf h
  have he := u.compare (z := 0) u.upper (by simp)
  rw [Real.exp_zero,mul_one] at he
  rw [samples_card,mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

end Primes
end MRField
#print axioms MRField.Primes.shapes
#print axioms MRField.Primes.sample_comparison
