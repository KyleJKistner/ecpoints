import MRField.JointCharacter
import MRField.RoomToSpare

/-!
# One sequence of arithmetic experiments

Along the sequence the density is bounded away from zero. All fixed
finite-history estimates hold eventually, with the same vanishing
error for every admissible interval, history and bounded test.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m n : ℕ} [hp : Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {E : Character k → Prop}


structure Series (s : Setup h n) (c : Atom (Arch.number k) n → A)
    (E : Character k → Prop) (a b : ℝ) (J : ℕ) (ε : ℝ) where
  height : ℕ → ℕ
  index : ℕ → ℕ
  cutoff : ℕ → ℝ
  trial : ∀ d, Experiment s c E (height d) (cutoff d) a b (index d) J ε
  high : Tendsto height atTop atTop
  long : Tendsto index atTop atTop
  large : Tendsto cutoff atTop atTop
  ample : ∀ D : ℝ, 1 ≤ D → ∀ᶠ d in atTop, Ample (cutoff d) D (index d)
  estimates : ∀ (N : ℕ) [NeZero N] (C : ℝ), 2 ≤ C →
    ∀ᶠ d in atTop, Budget L N (cutoff d) (height d) C (index d)

theorem series_of_persists (hh : 2 ≤ H) (hB : 0 < B) (hj : 0 < J)
    (hw : ∀ (N : ℕ) [NeZero N], Wide L N H J)
    (he : persists s c E B H a b J ε) :
    Nonempty (Series s c E a b J ε) := by
  have ha (d : ℕ) := (he.and_eventually (eventually_ge_atTop d)).exists
  choose x hx using ha
  have ht : Tendsto x atTop atTop :=
    tendsto_atTop_mono (fun d => (hx d).2) tendsto_id
  have hs := (growing hh hB).comp ht
  have hc : Tendsto (fun i => threshold H i J) atTop atTop :=
    (edge_unbounded (one_lt_two.trans_le hh)).comp (quotient_grows hj)
  refine ⟨⟨x,steps H B ∘ x,(fun i => threshold H i J) ∘ steps H B ∘ x,
    fun d => (hx d).1.some,ht,hs,hc.comp hs,
    fun D hd => hs.eventually (eventually_ample hh hj hd),?_⟩⟩
  intro N _ C hC
  exact ht.eventually (large_budget hh hj hB hC (hw N))

namespace Series
variable (S : Series s c E a b J ε)

theorem error : Tendsto (fun d => 8 * width (S.index d)) atTop (𝓝 0) := by
  simpa [width] using (((inverse_decay.comp S.long).pow 3).const_mul 8)

theorem uniform {N : ℕ} [NeZero N] {C τ : ℝ} (hc : 2 ≤ C) (ht : 0 < τ) :
    ∀ᶠ d in atTop, Budget L N (S.cutoff d) (S.height d) C (S.index d) ∧
      8 * width (S.index d) < τ :=
  (S.estimates N C hc).and (S.error.eventually (gt_mem_nhds ht))

end Series
end Sampling
end MRField
#print axioms MRField.Sampling.series_of_persists
