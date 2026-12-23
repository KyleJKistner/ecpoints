import MRField.Probe
import MRField.SwitchPhase

/-!
# A uniform error for all old histories in one experiment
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


open Frobenius Arrays
namespace Experiment.Axes.Panel
open Symbols Finset Local IntermediateField
open scoped BigOperators
variable {l : ℕ} {e : Experiment s c E x U a b i J ε} {r : e.Axes l}
    {P : e.Vector → Prop} {F : r.Panel P} {hn : 1 < n} {j : Fin l} {M : Menu L n}
    {C : ℝ} [NeZero m]

def Readable (F : r.Panel P) (hn : 1 < n) (j : Fin l) (M : Menu L n)
    (m : ℕ) (C : ℝ) (label : F.Marked hn j M → ZMod p)
    (score : F.Marked hn j M → ℝ) :=
  ∃ (Q : Probe F M m C) (law : MRChecks.Sampling.Law p) (b : Q.Fibre j ≃ law.Ω),
    ∀ w, label w = law.label (b (Q.read w)) ∧ score w = law.score (b (Q.read w))

theorem Readable.bound {label : F.Marked hn j M → ZMod p}
    {score : F.Marked hn j M → ℝ}
    (H : F.Readable hn j M m C label score) [Nonempty (F.Marked hn j M)]
    (budget : Budget L m U x C i) (ha : Ample U (2*C^2) i)
    {δ : ℝ} (hd : 4 * tolerance L i ≤ δ)
    : Phase.UniformLabel (fun _ => True) label score δ := by
  obtain ⟨Q,law,b,he⟩ := H
  have hq : ∀ f : law.Ω → ℝ, (∀ w, |f w| ≤ 1) →
      |(𝔼 w : F.Marked hn j M, f (b (Q.read w))) - 𝔼 s, f s| ≤ 2*tolerance L i := by
    intro f hf
    have ht := Q.signed (hn := hn) budget ha (fun g => f (b g)) (fun _ => hf _)
    have hh : (𝔼 g, f (b g)) = 𝔼 s, f s := Fintype.expect_equiv b _ _ fun _ => rfl
    rwa [hh] at ht
  have hu := Phase.of_law law (fun w : F.Marked hn j M => b (Q.read w)) hq
  have hv := hu.congr (l := label) (s := score)
    (fun w _ => (he w).1.symm) (fun w _ => (he w).2.symm)
  intro f hf
  exact (hv f hf).trans (by linarith)

end Experiment.Axes.Panel

namespace Series.Family
variable {T : Series s c E a b J ε} {l : ℕ} (D : T.Family l) {C δ : ℝ}

theorem precise (m : ℕ) [NeZero m] (hc : 2 ≤ C) (hd : 0 < δ) :
    ∀ᶠ d in atTop,
      let v := D.stage d
      Budget L m (T.cutoff v) (T.height v) C (T.index v) ∧
      Ample (T.cutoff v) (2*C^2) (T.index v) ∧
      4 * tolerance L (T.index v) ≤ δ := by
  have h : Tendsto (fun v => 4 * tolerance L (T.index v)) atTop (𝓝 0) := by
    simpa using (tolerance_zero (L := L) T.long).const_mul 4
  filter_upwards [D.grows.eventually (T.estimates m C hc),
    D.grows.eventually (T.ample (2*C^2) (by nlinarith)),
    D.grows.eventually (h.eventually (ge_mem_nhds hd))] with d h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

end Series.Family
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.Axes.Panel.Readable.bound
#print axioms MRField.Sampling.Series.Family.precise
