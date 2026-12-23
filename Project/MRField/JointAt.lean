import MRField.PhaseAgreement
import MRField.MarkedStep

/-!
# A finite group hypothesis sufficient for the conditional moment bound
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
    {q u : Vertex (Fin l)} {Y : Type} [TopologicalSpace Y]
    {R : Rules ((D.rich he hn menu).X d) Y}
    {A₀ F Z U₀ : Set (Space (Fin l) Y)} {S V W : Finset (Tag (Fin l))} [NeZero m]

def JointAt (m : ℕ) (C : ℝ) (q u : Vertex (Fin l)) (K : Finset (Fin l))
    (z : Fin l) (read : Reading R p S F) (v : Options ((D.rich he hn menu).X d)) :=
  ∃ (Q : Probe (D.panels d) (menu d z) m C)
    (φ : Q.Fibre z → Finset (Fin l) → ZMod p),
    Shifts (K.erase z) φ ∧
    ∀ y H, H ∈ (K.erase z).powerset → φ (Q.read (hn := hn) y) H = values read q u z v y H

omit [NeZero m] in
theorem one_history (G : Mesh q u M) (B₀ : Masks q K A₀) (read : Reading R p S F)
    (hZ : Z ∈ tests (Fin l) Y V)
    (hi : inside M B₀.support) (ht : inside M S) (hv : inside M V)
    (hs : Disjoint S (MRChecks.Predicate.tags u)) (off : (z,q z) ∉ V)
    (w : Matrix ((D.rich he hn menu).X d) M)
    (hist : D.JointAt he hn menu m C q u K z read (G.decode w)) :
    (D.panels d).Readable hn z (menu d z) m C
      (G.label read ∘ replace z (G.slot z) w)
      (G.score (K.erase z) (G.old B₀ R z Z) (G.label read) ∘ replace z (G.slot z) w) := by
  obtain ⟨Q,φ,hφ,hq⟩ := hist
  refine ⟨Q,hφ.law (G.oldCorners B₀ R z Z w),Equiv.refl _,fun y => ?_⟩
  exact G.agreement B₀ read hZ hi ht hv hs off w y (hq y)

end Series.Family
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Family.one_history
