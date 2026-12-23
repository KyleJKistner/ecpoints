import MRField.Release.QAProbeReceipt
import MRField.Release.QAProbeSlotOption

/-! Reading the aggregate guard and the exact old span on every
replacement copy in the test event, independently of the lattice. -/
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

include hu stored ok

theorem guard_report (z : Tag (Fin l) → Bool) :
    guard (G z) ∧ D.span (G z) = Z := by
  have small : changed W q u j z ⊆ h₀ := filter_subset _ _
  have hz := ok (changed W q u j z) (mem_powerset.mpr small)
  have ev := D.receipt_read hn M guard code m₀ event₀ stored draws
    (replace L Y n (corner W u j v a z (q := q)))
  have h := (D.receipt_iff hn M guard _ Z).mp (ev.symm.trans hz.2)
  rw [copied W fr u j n v a F hn M draws hu z] at h
  exact ⟨h.1.2,h.2⟩

include act in
theorem guard_values
    (cover : (∀ z, guard (G z) ∧ D.span (G z) = Z) →
      ∀ x ∈ W.read H (flags l Γ Λ H v a ω),
        Nonempty (MRChecks.Replacement.Raw (tags q u) Z j x))
    (x : Value W) (hx : x ∈ MRChecks.Layout.values W j (flags l Γ Λ h₀ v a ω)) :
    Nonempty (MRChecks.Replacement.Raw (tags q u) Z j x) := by
  rw [MRChecks.Layout.values,ite_eq_left act,MRChecks.Layout.support,ite_eq_left act] at hx
  exact cover (guard_report W fr u j n v a F hn M draws D guard code m₀ event₀ Z hu stored ok) x hx

end QAProbe.Slot
#print axioms QAProbe.Slot.guard_report
#print axioms QAProbe.Slot.guard_values
