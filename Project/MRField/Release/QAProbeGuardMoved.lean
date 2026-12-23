import MRField.Release.QAProbeGuardValues

/-! Passing from the range in the actual moved flag to the
replacement calculation in the coordinates of the copied boxes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6200
namespace QAProbe.Slot
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Γ Λ : Type} (W : Plan p l Λ)

open Panel

open MRChecks.Relabel MRChecks.Differences MRChecks.Raw
open MRChecks.Replacement
open QAProbe.Native
open MRField.Arrays QAProbe.Record QAProbe.ReadingPlan
open MRChecks.Tags MRChecks.ReadStep MRChecks.Predicate MRChecks.Patterns MeasureTheory
open scoped MeasureTheory
variable {q : Vertex (Fin l)} {I : Finset (Fin l)}
    {θ : ProbabilityMeasure (Records l Γ Λ)}
    {A' : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ Λ))}
    {E : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ)}
    {R : Cut A' q E} (fr : Frame R.aux q I)
    (u : Vertex (Fin l)) (j : Slots l)
    (n : Names (data fr W u) (moving fr W u j) → Tag (Fin l))
    (v a : Vertex (Fin l))
    (F : r.Panel e.event) (hn : 1 < p^(m+1)) (M : Fin l → Catalogue K)
    (draws : Options (decorated F hn M))

local notation "L" => data fr W u
local notation "Y" => moving fr W u j
local notation "H" => j.image Prod.fst
local notation "w" => upper F hn M (root W fr u j n v) draws

local notation "B" => changes W fr u j n v a F hn M draws
local notation "N" => node q u w B j

variable (D : Design F W) (guard : (Fin 3 → F.Vertex) → Prop)
    (code : Question W ↪ ℕ) (m₀ : Marking (decorated F hn M) Γ Λ)
    (event₀ : (∀ i, decorated F hn M i) → Prop)
    (Z : Observation W) (act : active W j)
    (hu : Disjoint (keep fr) (MRChecks.Predicate.tags u))
    (stored : Stores code (D.poll hn M guard) m₀)

local notation "ω" => Rules.record (Marking.rules m₀ event₀) draws
local notation "h₀" => MRChecks.Layout.support W j
local notation "G" => copies q u w B
local notation "A₀" => upper F hn M v draws
local notation "A₁" => upper F hn M a draws

variable (ok : Rules.record (Marking.rules m₀ event₀) draws ∈
  MRChecks.Patch.all (test code (data fr W u) (moving fr W u j) n Z) v a
    (MRChecks.Layout.support W j))

include act in
theorem raw_of_range
    (e : W.read H (flags l Γ Λ H v a ω) = Set.range (fun g => D.val A₀ A₁ g H))
    (gen : ∀ g, Nonempty (MRChecks.Replacement.Raw (tags q u) Z j
      (D.val (N (lift lo)) (N (lift hi)) g H)))
    (y : Value W) (hy : y ∈ W.read H (flags l Γ Λ H v a ω)) :
    Nonempty (MRChecks.Replacement.Raw (tags q u) Z j y) := by
  obtain ⟨g,rfl⟩ := Set.ext_iff.mp e y |>.mp hy
  have low := bottom W fr u j n v a F hn M draws act
  have up := top W fr u j n v a F hn M draws act
  dsimp only
  rw [← D.agree A₀ (N (lift hi)) A₁ g H up,← low]
  exact gen g

end QAProbe.Slot
#print axioms QAProbe.Slot.raw_of_range
