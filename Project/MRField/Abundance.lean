import MRField.Rectangle
import MRField.ActualExperiment

/-!
# Large grids along a single sequence with positive density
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


open Experiment Experiment.Axes.Panel SAV

theorem Series.rectangles (T : Series s c E a b J ε) (hn : 1 < n)
    (he : 0 < ε) (hb : 0 < b) (l M : ℕ) [NeZero M] (Γ : Type)
    [Fintype Γ] [Nonempty Γ] :
    ∀ᶠ d in atTop, ∃ r : (T.trial d).Axes l, ∃ F : r.Panel (T.trial d).event,
      ∀ f : F.Vertex → Γ, Nonempty (F.Rectangle M f) := by
  let mass := (ε / (Fintype.card (Color n l × Γ) : ℝ)) ^ (M^l)
  have hm : 0 < mass := by unfold mass; positivity
  let τ := mass / ((l:ℝ)+1)
  have ht : 0 < τ := by unfold τ; positivity
  have hs : (l:ℝ) * τ < mass := by
    rw [show (l:ℝ)*τ = mass-τ by
      have h := div_mul_cancel₀ mass (by positivity : (l:ℝ)+1 ≠ 0)
      change τ * ((l:ℝ)+1) = mass at h
      linarith]
    exact sub_lt_self _ ht
  filter_upwards [T.enough hb l,T.distinct hn M ht] with d hd hn'
  let r := (T.trial d).first hd
  exact ⟨r,r.actual.some,fun f => r.actual.some.find he hn' hs f⟩

theorem positive_series (V : AbVar k) (s : Setup h (p^(m+1))) (ho : 2 < p)
    (hf : ¬ QuestionA V p (m+1)) :
    ∃ r < m+1, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ J : ℕ, 0 < J → 2*a ≤ b*J →
        ∀ (A : Type) (c : Atom (Arch.number k) (p^(m+1)) → A),
        ∃ ε : ℝ, 0 < ε ∧ Nonempty (Series s c (atLayer V p r (m+1)) a b J ε) := by
  have hn := ho.trans_le (le_self_pow₀ hp.out.one_lt.le (Nat.succ_ne_zero m))
  have := Auxiliary.complex s.primitive hn
  obtain ⟨r,hr,B,H,a,b,hB,hh,ha,hb,h₀⟩ := forced_scenario V s ho hf
  refine ⟨r,hr,a,b,ha,hb,fun J hj hJ A c => ?_⟩
  obtain ⟨ε,he,hp⟩ := h₀ J hj hJ A c
  exact ⟨ε,he,series_of_persists hh hB hj (fun N _ => wide L N hh hj) hp⟩

theorem series_for (V : AbVar k) (s : Setup h (p^(m+1))) (ho : 2 < p)
    (hf : ¬ QuestionA V p (m+1)) :
    ∃ r < m+1, ∃ (a b : ℝ) (J : ℕ), 0 < a ∧ 0 < b ∧ 0 < J ∧ 2*a ≤ b*J ∧
      ∀ (A : Type) (c : Atom (Arch.number k) (p^(m+1)) → A),
      ∃ ε : ℝ, 0 < ε ∧ Nonempty (Series s c (atLayer V p r (m+1)) a b J ε) := by
  obtain ⟨r,hr,a,b,ha,hb,hc⟩ := positive_series V s ho hf
  obtain ⟨J,hJ⟩ := exists_nat_gt (2*a/b)
  have hj : 0 < J := by exact_mod_cast lt_trans (by positivity : (0:ℝ) < 2*a/b) hJ
  have hm := (div_lt_iff₀' hb).mp hJ
  exact ⟨r,hr,a,b,J,ha,hb,hj,hm.le,hc J hj hm.le⟩

end Sampling
end MRField
#print axioms MRField.Sampling.Series.rectangles
#print axioms MRField.Sampling.series_for
