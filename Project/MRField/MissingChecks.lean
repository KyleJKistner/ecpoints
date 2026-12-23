import MRField.DefeatedView
import MRField.Release.QAProbeForce

/-! # A failed marked test must lack an observation or an old grid -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 9400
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
  {H a b ε : ℝ} {x B i j J : ℕ} {E : Character k → Prop}


open Arrays MRChecks.Relabel MRChecks.Tags MeasureTheory
open MRChecks.Patterns MRChecks.Blocks
namespace Series.Window
variable {f : Character k → Finset ℕ} {d colors l cap : ℕ}
    (W : Window s c E f a b J ε p d colors l cap)
    (he : 0 < ε) (hn : 1 < n) (menu : ℕ → Fin W.count → Menu L n)
    {Γ Λ : Type} [Fintype Γ] [Fintype Λ]



variable (r : (W.series he hn menu).Program Γ Λ)
    (palette : Γ → Fin W.count → Fin colors) (q : Vertex (Fin W.count))


local notation "S" => description (L := Λ) palette
local notation "Z" => W.series he hn menu
local notation "e₀" => half_pos (half_pos he)

open MRChecks.Layout MRChecks.ReadStep MRChecks.Patch MRChecks.Scored MRChecks.Twin
variable {W he hn menu r palette q} (t : W.Blocked he hn menu r palette q)
    {R U V : Type} [CommRing R] [AddCommGroup U] [AddCommGroup V] [Module R U] [Module R V]
    {π : R} {h₀ : ℕ} (D : FinitePair.Data π h₀ W.count colors Λ U V)
local notation "T₀" => Blocked.table t
local notation "col" => palette t.i
local notation "sch" => W.schedule
local notation "v₀" => Blocked.singleton t

open MRChecks.Indexing MRChecks.Directions FinitePair Finset
variable {H₀ : Type} [Mul H₀] (ρ : H₀ → Module.End R U) (σ : H₀ → Module.End R V)
    {e : ℕ} (build : ∀ a : Candidate ρ σ D e, a.Test p)
local notation "Req" => Candidate ρ σ D e


open QAProbe QAProbe.Record
variable (a₁ : Candidate ρ σ D e) (v : a₁.View) (fr : Frame t.cut.aux q v.K)
local notation "P₀" => Candidate.View.plan v (build a₁)

/-- All hypotheses involving the limiting law are recovered from the blocked window. -/
def RecordedStep :=
  ∃ (M : Finset (Tag (Fin W.count))) (Y : Set (Records W.count Γ Λ)),
    (fr.o,q fr.o) ∉ M ∧ Y ∈ tests _ _ M ∧
    (∀ᶠ d₀ in t.g, ∀ x, Marked.apart W.family e₀ hn menu (Marked.pair fr) d₀ x →
      Marked.observe W.family e₀ hn menu r d₀ x ∈ Marked.good fr →
      Marked.observe W.family e₀ hn menu r d₀ x ∈ (S).B q →
      Marked.observe W.family e₀ hn menu r d₀ x ∈ Y) ∧
    (∀ u, (∀ i, q i ≠ u i) → Disjoint (keep fr ∪ M) (MRChecks.Predicate.tags u) →
      W.family.GridData e₀ hn menu r (flags W.count Γ Λ) t.cut t.g fr P₀ Y M u)

theorem missing_record
    (exposed : Exposed t D ρ σ build a₁ v)
    (failed : Rejects t D ρ σ a₁ v) :
    ∃ fr : Frame t.cut.aux q v.K, fr.z = v.z ∧ fr.o = v.o ∧
      ¬ RecordedStep t D ρ σ build a₁ v fr := by
  obtain ⟨f,hz,ho,no⟩ := failed
  refine ⟨f,hz,ho,?_⟩
  rintro ⟨M,Y,skip,mask,sample,grids⟩
  have eq : (P₀).J = v.K.erase f.z := by rw [hz]
  have size : 2 ≤ v.K.card := (show 2 ≤ W.u+l+4 by omega).trans exposed.2.2.1
  exact no (Marked.step W.family e₀ hn menu r f t.le t.lim t.stable
    (MRChecks.ArrayLaw.regular S (fun σ₀ h₁ => ((Z).symmetric r palette σ₀ h₁).filter_mono t.le) t.lim)
    ((S).closed q) eq size exposed.2.2.2.2 skip mask sample grids)

end Series.Window
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Window.missing_record
