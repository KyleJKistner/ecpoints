import MRField.MarkedEndpoint
import MRField.FiniteLayout
import MRField.InitialDepth

/-! # Conditional reading steps with actual finite-level pairings

Only the scored plateaux require a test. Its domains, projections
and pairing must be selected before choosing either order.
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



structure Coupled (g : Filter ℕ) (O : Record (Fin l) (Records l Γ Λ) Λ)
    (R₀ : Cut A' q base) (goal : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ))
    (p : ℕ) [Fact p.Prime] (sch : Schedule l M colors) (cap : ℕ)
    (col : Fin l → Fin colors) where
  R : Type
  [ringR : CommRing R]
  X : Type
  Y : Type
  [ax : AddCommGroup X]
  [ay : AddCommGroup Y]
  [mx : Module R X]
  [my : Module R Y]
  π : R
  height : ℕ
  modules : FinitePair.Data π height l colors Λ X Y
  bound : colors * modules.left.grade.cap + colors * modules.right.grade.cap ≤ cap
  faces : depth modules.left (seen O R₀) → depth modules.right (seen O R₀) →
    ∀ j < M, ∀ w : MRChecks.Blocks.Order l,
    score modules.left (seen O R₀) (first w (sch.n j)) =
      score modules.left (seen O R₀) (front w (sch.n j+2)) →
    score modules.right (seen O R₀) (second w (sch.n j)) =
      score modules.right (seen O R₀) (front w (sch.n j+2)) →
    ∀ z y b, Triple col w (sch.n j) z y b →
    ∃ G : modules.Test (seen O R₀) (col z) (front w (sch.n j+2)) p,
    ∀ d ≤ 1, ∀ v : MRChecks.Directions.Split ((MRChecks.Indexing.initial w (sch.n j+d)).erase z),
      MRChecks.Indexing.normal v y b →
      let P := G.plan v
      wins P (seen O R₀) →
      ∃ frame : Frame R₀.aux q (MRChecks.Indexing.initial w (sch.n j+d)),
        frame.z = z ∧ (w frame.o).val = sch.n j+d ∧
          Nonempty (D.StepData he hn menu r O R₀ g goal frame P)

attribute [instance] Coupled.ringR Coupled.ax Coupled.ay Coupled.mx Coupled.my

include lim in
theorem finite_endpoint (le : g ≤ atTop) (stable : Fixed O R₀)
    (target : Regular A' ∅ goal) (length : ∀ j, 2 ≤ sch.n j)
    {col : Fin l → Fin colors} (H : D.Coupled he hn menu r g O R₀ goal p sch cap col)
    (lp : depth H.modules.left (seen O R₀)) (rp : depth H.modules.right (seen O R₀)) :
    Nonempty (MRChecks.Endpoint.Supply (θ : Measure (Records l Γ Λ)) p sch
      (chain (tests _ _) q) (goal q) (R₀.event q) cap) := by
  refine ⟨⟨col,score H.modules.left (seen O R₀),score H.modules.right (seen O R₀),
    MRChecks.Scored.growing _ _ lp,MRChecks.Scored.growing _ _ rp,
    fun I => (Nat.add_le_add (MRChecks.Scored.maximum _ _ I) (MRChecks.Scored.maximum _ _ I)).trans H.bound,?_⟩⟩
  intro j hj w left right z y b triple
  obtain ⟨G,face⟩ := H.faces lp rp j hj w left right z y b triple
  obtain ⟨hl,hr⟩ := included w (sch.n j)
  refine ⟨G.common (sch.n j),G.generates lp rp _ hl hr left right,?_⟩
  intro d hd detect
  have fit := sch.fits j hj
  have ok : sch.n j+d ≤ l := by omega
  obtain ⟨v,hv,det⟩ := G.build triple ok detect
  obtain ⟨frame,hz,ho,⟨data⟩⟩ := face d hd v hv det
  have count : 2 ≤ (MRChecks.Indexing.initial w (sch.n j+d)).card := by
    rw [MRChecks.Indexing.size w ok]
    exact (length _).trans (Nat.le_add_right _ _)
  have recStep := D.step he hn menu r lim le stable target frame
    (by rw [hz]) count det data
  have success := MRChecks.Records.experiment (θ : Measure (Records l Γ Λ)) (tests _ _)
    p _ _ _ _ generated recStep.some
  rw [MRChecks.ArrayData.add w ho,MRChecks.ArrayData.sets] at success
  exact success

def Coupled.covers {col : Fin l → Fin colors} (H : D.Coupled he hn menu r g O R₀ goal p sch cap col)
    (v : Λ) := Initial.covers H.modules.left v ∧ Initial.covers H.modules.right v

include lim in
theorem finite_endpoint_at (le : g ≤ atTop) (stable : Fixed O R₀)
    (target : Regular A' ∅ goal) (length : ∀ j, 2 ≤ sch.n j)
    {col : Fin l → Fin colors} (H : D.Coupled he hn menu r g O R₀ goal p sch cap col)
    {v : Λ} (mem : v ∈ seen O R₀ ∅) (valid : H.covers D he hn menu r v) :
    Nonempty (MRChecks.Endpoint.Supply (θ : Measure (Records l Γ Λ)) p sch
      (chain (tests _ _) q) (goal q) (R₀.event q) cap) :=
  D.finite_endpoint he hn menu r lim le stable target length H
    (Initial.one H.modules.left _ mem valid.1)
    (Initial.one H.modules.right _ mem valid.2)

end Series.Family
end Sampling
end MRField

#print axioms MRField.Sampling.Series.Family.finite_endpoint
