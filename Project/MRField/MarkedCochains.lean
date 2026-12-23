import MRField.FibreShifts
import MRField.JointEvidence

/-!
# The old cochains required for an experiment on marked primes

The span is the sole joint arithmetic observation. The quotient has
the actual outgoing Kummer map on the split-prime field. The values are
taken on the common marks and compared before summation or passage to a limit.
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


open Arrays Phase Experiment.Axes.Panel Finset
open MRChecks.Relabel MRChecks.Tags MeasureTheory
namespace Series.Family
variable {T : Series s c E a b J ε} {l : ℕ} (D : T.Family l)
    (he : 0 < ε) (hn : 1 < n) (menu : ℕ → Fin l → Menu L n)
    {C δ : ℝ} {d M : ℕ} {z : Fin l} {K : Finset (Fin l)}
    {q u : Vertex (Fin l)}
    {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
    {A₀ F Z U₀ : Set (Records l Γ Λ)} {S V W : Finset (Tag (Fin l))} [NeZero m]
    (r : (D.rich he hn menu).Program Γ Λ)

open MRChecks.Approximation MRChecks.Predicate

open MRChecks.Layout
variable {P : Plan p l Λ} {Ω₀ : Set (Observation P)} {t : MRChecks.Scored.Table l Λ}


abbrev Over (d : ℕ) (z : Fin l) (P : Plan p l Λ) (Q : Probe (D.panels d) (menu d z) m C) :=
  OldReadings P (Subgroup.inclusion (GK_antitone h))
    (Q.proj.comp (menu d z).q) Q.restriction ((D.panels d).outgoing z)

def Displays (m : ℕ) (C : ℝ) (q u : Vertex (Fin l)) (z : Fin l)
    (S : Finset (Tag (Fin l))) (F U₀ : Set (Records l Γ Λ)) (P : Plan p l Λ)
    (Ω₀ : Set (Observation P)) :=
  ∀ᶠ d in atTop, let R := (r d).rules ((D.rich he hn menu).event d)
                ∃ read : Reading R p S F, ∀ v, R.record v ∈ U₀ →
                  ∃ (Q : Probe (D.panels d) (menu d z) m C)
                    (O : D.Over menu d z P Q), O.span ∈ Ω₀ ∧
                    ∀ y H, H ∈ P.J.powerset →
                      O.corners (Q.read (hn := hn) y) H = Phase.values read q u z v y H

omit [NeZero m] [Fintype Γ] [Fintype Λ] in
theorem represented (eq : P.J = K.erase z)
    (shows : D.Displays he hn menu r m C q u z S F U₀ P Ω₀)
    (joint : ∀ W ∈ Ω₀, MRChecks.Joint.isolates (MRChecks.Layout.U P t) W)
    (det : wins P t) :
    D.Represented he hn menu r m p C q u K z S F U₀ := by
  filter_upwards [shows] with d h
  obtain ⟨read,hr⟩ := h
  refine ⟨read,fun v hv => ?_⟩
  obtain ⟨Q,O,mem,ho⟩ := hr v hv
  unfold JointAt
  rw [← eq]
  exact ⟨Q,O.corners,O.shifts Q.onto (joint _ mem) det,ho⟩

end Series.Family
end Sampling
end MRField

#print axioms MRField.Sampling.Series.Family.represented
