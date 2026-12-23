import MRField.JointAt

/-!
# Conditional moments from the joint quotient, before taking a limit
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

open MRChecks.Approximation MRChecks.Predicate MRField.Sampling.Uniform
variable [MeasurableSpace Y] [OpensMeasurableSpace (Space (Fin l) Y)]

theorem finite (G : Mesh q u M) (B₀ : Masks q K A₀) (hz : z ∈ K)
    (read : Reading R p S F)
    (hZ : Z ∈ tests (Fin l) Y V) (hF : F ∈ tests (Fin l) Y S)
    (hU : U₀ ∈ tests (Fin l) Y W)
    (hi : inside M B₀.support) (ht : inside M S) (hv : inside M V)
    (hw : inside M W)
    (ho : Disjoint B₀.support (tags u)) (hs : Disjoint S (tags u))
    (hh : Disjoint V (tags u)) (off : (z,q z) ∉ V) (skip : (z,q z) ∉ W)
    (hd : 0 < δ)
    (budget : Budget L m (T.cutoff (D.stage d)) (T.height (D.stage d)) C (T.index (D.stage d)))
    (ha : Ample (T.cutoff (D.stage d)) (2*C^2) (T.index (D.stage d)))
    (htol : 4 * tolerance L (T.index (D.stage d)) ≤ δ)
    (hist : ∀ v, R.record v ∈ U₀ → D.JointAt he hn menu m C q u K z read v) :
    FiniteTest p (K.erase z).card (corr (R.law : Measure (Space (Fin l) Y)) A₀ F Z (1/(p:ℝ)))
      ((R.law : Measure (Space (Fin l) Y)).real (miss (moved q u (K.erase z)) U₀ Z)) δ := by
  refine G.finish B₀ R hz read hZ hF hU hi ht hv hw ho hs hh skip hd (fun _ => False)
    (by simpa [prob] using hd.le) (fun _ _ => Iff.rfl) ?_
  intro w hw'
  exact D.arithmetic he hn menu budget ha htol _ _
    (D.one_history he hn menu G B₀ read hZ hi ht hv hs off w (hist _ hw'.1))

end Series.Family
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Family.finite
