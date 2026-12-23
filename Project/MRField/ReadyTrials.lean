import MRField.Selected

/-!
# The retained marked sample eventually admits the exact product description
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

open Cells Euler
variable {A : Type} {a b X U ε : ℝ} {i J x : ℕ}
  {c : Atom (Arch.number k) n → A} {P : A → Prop}
  {f : Arch.number k →+* L}

variable {H : ℝ} {B : ℕ}

def steps (H : ℝ) (B x : ℕ) := depth H ((x:ℝ)/B)

def threshold (H : ℝ) (i J : ℕ) := edge H (i/J)

theorem growing (hh : 2 ≤ H) (hB : 0 < B) : Tendsto (steps H B) atTop atTop :=
  (depth_tendsto (one_lt_two.trans_le hh)).comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity))

theorem threshold_pos (hh : 2 ≤ H) (i J : ℕ) : 0 < threshold H i J := by
  have : 0 < H := by linarith
  unfold threshold edge
  positivity

theorem retained (hB : 0 < B) (hh : 2 ≤ H) (ha : 0 < a) (hb : 0 < b)
    (hc : readout c P f) (s : Section S n) (E : Character k → Prop)
    (hj : 0 < J) (hr : 2*a ≤ b*J) :
    ∀ᶠ x : ℕ in atTop, ∀ z ∈ kept s E x (skip f S n B H a b J x),
      Covered c P S (threshold H (steps H B x) J) x a b (steps H B x) J z := by
  filter_upwards [(growing hh hB).eventually (scales_above hh hj),
    (growing hh hB).eventually (round_bound a ha)] with x h₁ h₂ z hz
  let i := steps H B x
  let U := threshold H i J
  have hw := widen hz.1
  have h : Shape f (domain S (2*x)) H a b J i z.2 :=
    Classical.byContradiction fun he => hz.2.1 ⟨hw,he⟩
  have hd := (mem_window.mp (mem_words.mp (Finset.mem_coe.mp hw.2))).1
  have h₃ := ready (threshold_pos hh i J) h₁ hc (Finset.mem_coe.mp hz.1.2)
    hd h.1.1 (h₂ _ h.1.1) h.2 h.1.2.2 h.1.2.1 hr ha hb
  exact ⟨hz.1.1,h₃⟩

def target (s : Section S n) (E : Character k → Prop) (x : ℕ) (z : Trial k n) :=
  decode s z ∈ marks k n x ∧ E (decode s z)

def Dense (c : Atom (Arch.number k) n → A) (P : A → Prop)
    (s : Section S n) (E : Character k → Prop)
    (x B : ℕ) (H a b : ℝ) (J : ℕ) (ε : ℝ) :=
  let i := steps H B x
  let U := threshold H i J
  ∃ ν ∈ allowed S n, ∃ T, Ready P U x a b i J T ∧
    ε * (chamber c S U i ν T).ncard <
      ({z ∈ chamber c S U i ν T | target s E x z}.ncard : ℝ)

theorem positive_product (hB : 0 < B) (hh : 2 ≤ H) (ha : 0 < a) (hb : 0 < b)
    (hc : readout c P f) (s : Section S n) (E : Character k → Prop)
    (hj : 0 < J) (hr : 2*a ≤ b*J)
    (h : ¬ Tendsto (frequency f s E B H a b J) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ x : ℕ in atTop, Dense c P s E x B H a b J ε := by
  have hex : ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ x : ℕ in atTop, ε < frequency f s E B H a b J x := by
    by_contra! hu
    refine h (tendsto_order.mpr ⟨fun y hy => Eventually.of_forall fun x =>
      hy.trans_le (by unfold frequency; positivity),fun y hy => ?_⟩)
    exact (hu _ (half_pos hy)).mono (fun x hx => hx.trans_lt (half_lt_self hy))
  obtain ⟨ε,he,hu⟩ := hex
  refine ⟨ε,he,?_⟩
  apply (hu.and_eventually (retained hB hh ha hb hc s E hj hr)).mono
  rintro x ⟨hx,hv⟩
  apply select (threshold_pos hh (steps H B x) J) he.le _ hv (fun _ hz => hz.2.2)
  have hy : 0 < ((samples S n (2*x)).ncard:ℝ) := by
    by_contra! h₀
    rw [frequency,le_antisymm h₀ (Nat.cast_nonneg _),div_zero] at hx
    exact he.not_gt hx
  exact (lt_div_iff₀ hy).mp hx

end Sampling
end MRField
#print axioms MRField.Sampling.positive_product
