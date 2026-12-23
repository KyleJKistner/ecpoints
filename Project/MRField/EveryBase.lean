import MRField.Abundance

/-! # Simultaneous prime estimates over the fields needed by the different ramification orders -/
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

def Series.everyBase (T : Series s c E a b J ε) :=
  ∀ (M : IntermediateField ℚ ℂ) [NumberField M] [IsTotallyComplex M],
    ∀ (N : ℕ) [NeZero N] (C : ℝ), 2 ≤ C →
      ∀ᶠ d in atTop, Budget M N (T.cutoff d) (T.height d) C (T.index d)

theorem every_base [IsTotallyComplex L] (hh : 2 ≤ H) (hB : 0 < B) (hj : 0 < J)
    (he : persists s c E B H a b J ε) :
    ∃ T : Series s c E a b J ε, T.everyBase := by
  have ha (d : ℕ) := (he.and_eventually (eventually_ge_atTop d)).exists
  choose x hx using ha
  have ht : Tendsto x atTop atTop :=
    tendsto_atTop_mono (fun d => (hx d).2) tendsto_id
  have hs := (growing hh hB).comp ht
  have hc : Tendsto (fun i => threshold H i J) atTop atTop :=
    (edge_unbounded (one_lt_two.trans_le hh)).comp (quotient_grows hj)
  refine ⟨⟨x,steps H B ∘ x,(fun i => threshold H i J) ∘ steps H B ∘ x,
    fun d => (hx d).1.some,ht,hs,hc.comp hs,
    fun D hd => hs.eventually (eventually_ample hh hj hd),?_⟩,?_⟩
  · intro N _ C hC
    exact ht.eventually (large_budget hh hj hB hC (wide L N hh hj))
  intro M _ _ N _ C hC
  exact ht.eventually (large_budget hh hj hB hC (wide M N hh hj))

open SAV
theorem prepared_series (V : AbVar k) (s : Setup h (p^(m+1))) (ho : 2 < p)
    (hf : ¬ QuestionA V p (m+1)) :
    ∃ r < m+1, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ J : ℕ, 0 < J → 2*a ≤ b*J →
        ∀ (A : Type) (c : Atom (Arch.number k) (p^(m+1)) → A),
        ∃ ε : ℝ, 0 < ε ∧ ∃ T : Series s c (atLayer V p r (m+1)) a b J ε, T.everyBase := by
  have hn := ho.trans_le (le_self_pow₀ hp.out.one_lt.le (Nat.succ_ne_zero m))
  have := Auxiliary.complex s.primitive hn
  obtain ⟨r,hr,B,H,a,b,hB,hh,ha,hb,h₀⟩ := forced_scenario V s ho hf
  refine ⟨r,hr,a,b,ha,hb,fun J hj hJ A c => ?_⟩
  obtain ⟨ε,he,hp⟩ := h₀ J hj hJ A c
  exact ⟨ε,he,every_base hh hB hj hp⟩

end Sampling
end MRField
#print axioms MRField.Sampling.prepared_series
