import MRField.MarkedGrid

/-!
# Both signs of a selected pair from one arithmetic experiment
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

open MRChecks.ReadStep MRChecks.Patterns MRChecks.Patch
open scoped MeasureTheory
variable {g : Filter ℕ} [g.NeBot] {θ : ProbabilityMeasure (Records l Γ Λ)}
    (lim : Tendsto ((D.rich he hn menu).law r) g (𝓝 θ))
    {A' : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ Λ))}
    {base goal : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ)}
    {R₀ : Cut A' q base} {O : Record (Fin l) (Records l Γ Λ) Λ}

open MRChecks.Twin MRChecks.Blocks MRChecks.Scored
variable {colors cap : ℕ} {sch : Schedule l M colors}


structure Paired (g : Filter ℕ) (O : Record (Fin l) (Records l Γ Λ) Λ)
    (R₀ : Cut A' q base) (goal : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ))
    (p : ℕ) [Fact p.Prime] (sch : Schedule l M colors) (cap : ℕ)
    (col : Fin l → Fin colors) where
  modules : Pairing p l colors Λ
  bound : colors * modules.left.grade.cap + colors * modules.right.grade.cap ≤ cap
  joint : MRChecks.PairFlags.Joint modules
  faces : ∀ j < M, ∀ w : MRChecks.Blocks.Order l, ∀ z y b, Triple col w (sch.n j) z y b →
    ∀ W : Divided modules (seen O R₀) (col z) (front w (sch.n j+2)),
    ∀ d ≤ 1, ∀ v : MRChecks.Directions.Split ((MRChecks.Indexing.initial w (sch.n j+d)).erase z),
      MRChecks.Indexing.normal v y b →
      let P := MRChecks.Selected.plan (MRChecks.PairFlags.project joint W) v
      wins P (seen O R₀) →
      ∃ frame : Frame R₀.aux q (MRChecks.Indexing.initial w (sch.n j+d)),
        frame.z = z ∧ (w frame.o).val = sch.n j+d ∧
          Nonempty (D.StepData he hn menu r O R₀ g goal frame P)

include lim in
theorem endpoint (le : g ≤ atTop) (stable : Fixed O R₀)
    (target : Regular A' ∅ goal) (length : ∀ j, 2 ≤ sch.n j)
    {col : Fin l → Fin colors} (H : D.Paired he hn menu r g O R₀ goal p sch cap col)
    (lp : depth H.modules.left (seen O R₀)) (rp : depth H.modules.right (seen O R₀)) :
    Nonempty (MRChecks.Endpoint.Supply (θ : Measure (Records l Γ Λ)) p sch
      (chain (tests _ _) q) (goal q) (R₀.event q) cap) := by
  refine ⟨⟨col,score H.modules.left (seen O R₀),score H.modules.right (seen O R₀),
    MRChecks.Scored.growing _ _ lp,MRChecks.Scored.growing _ _ rp,
    fun I => (Nat.add_le_add (MRChecks.Scored.maximum _ _ I) (MRChecks.Scored.maximum _ _ I)).trans H.bound,?_⟩⟩
  intro j hj w left right z y b triple
  obtain ⟨W⟩ := divide H.modules (seen O R₀) (col z) (front w (sch.n j+2)) lp rp
  let G := MRChecks.PairFlags.project H.joint W
  obtain ⟨hl,hr⟩ := included w (sch.n j)
  refine ⟨common G (sch.n j),MRChecks.Twin.generates G lp rp _ hl hr left right,?_⟩
  intro d hd detect
  have fit := sch.fits j hj
  have ok : sch.n j+d ≤ l := by omega
  obtain ⟨v,hv,det⟩ := MRChecks.Selected.build G triple ok detect
  obtain ⟨frame,hz,ho,⟨data⟩⟩ := H.faces j hj w z y b triple W d hd v hv det
  have count : 2 ≤ (MRChecks.Indexing.initial w (sch.n j+d)).card := by
    rw [MRChecks.Indexing.size w ok]
    exact (length _).trans (Nat.le_add_right _ _)
  have recStep := D.step he hn menu r lim le stable target frame
    (by rw [hz]) count det data
  have success := MRChecks.Records.experiment (θ : Measure (Records l Γ Λ)) (tests _ _)
    p _ _ _ _ generated recStep.some
  rw [MRChecks.ArrayData.add w ho,MRChecks.ArrayData.sets] at success
  exact success

end Series.Family
end Sampling
end MRField

#print axioms MRField.Sampling.Series.Family.endpoint
