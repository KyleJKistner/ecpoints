import MRField.Release.QAProbeReceipt
import MRField.Release.QAProbeSlotProject

/-! A guarded span projects to every slot if its generators
occur in the corresponding active flags. -/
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

open MRChecks.Relabel QAProbe.Native
open MRField.Arrays QAProbe.Record QAProbe.ReadingPlan
open MRChecks.Tags MRChecks.ReadStep MRChecks.Predicate MRChecks.Patterns MeasureTheory
open scoped MeasureTheory
variable {q : Vertex (Fin l)} {I : Finset (Fin l)}
    {θ : ProbabilityMeasure (Records l Γ Λ)}
    {A' : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ Λ))}
    {E : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ)}
    {R : Cut A' q E} (fr : Frame R.aux q I)
    (u : Vertex (Fin l)) (j : Slots l)
    (F : r.Panel e.event) (D : Design F W) (guard : (Fin 3 → F.Vertex) → Prop)
    (hn : 1 < p^(m+1)) (M : Fin l → Catalogue K) (code : Question W ↪ ℕ)
    (m₀ : Marking (decorated F hn M) Γ Λ)
    (event₀ : (∀ i, decorated F hn M i) → Prop)
    (draws : Options (decorated F hn M))

local notation "L" => data fr W u
local notation "cols" => forget F hn M (get L draws)
local notation "H" => j.image Prod.fst
local notation "ω" => Rules.record (Marking.rules m₀ event₀) draws
local notation "read₀" => flags l Γ Λ (MRChecks.Layout.support W j) (start W fr) (choose q u j) ω
local notation "A₀" => upper F hn M (start W fr) draws
local notation "A₁" => upper F hn M (choose q u j) draws
local notation "flag" => flags l Γ Λ H (start W fr) (choose q u j) ω
variable (hit : active W j → guard (forget F hn M (get (data fr W u) draws)) →
    ∀ g, D.val (upper F hn M (start W fr) draws) (upper F hn M (choose q u j) draws)
      g (j.image Prod.fst) ∈ W.read (j.image Prod.fst)
      (flags l Γ Λ (j.image Prod.fst) (start W fr) (choose q u j)
        (Rules.record (Marking.rules m₀ event₀) draws)))
include hit

theorem guard_generator (ok : guard cols) (g : GK (Arch.number k)) :
    D.joint cols g j ∈ Submodule.span (ZMod p) (MRChecks.Layout.values W j read₀) := by
  by_cases act : active W j
  · rw [Design.joint,ite_eq_left act]
    apply Submodule.subset_span
    rw [MRChecks.Layout.values,ite_eq_left act,MRChecks.Layout.support,ite_eq_left act]
    rw [D.agree (cols 0) (slotAlt F cols j) A₁ g H (alt_choice W fr u j F hn M draws act)]
    exact hit act ok g
  rw [Design.joint,ite_eq_right act]
  exact Submodule.zero_mem _

theorem guard_project (stored : Stores code (D.poll hn M guard) m₀)
    (Z : Observation W) (hz : read fr code u ω = some Z)
    (y : MRChecks.Layout.Vector W) (hy : y ∈ Z) :
    y j ∈ Submodule.span (ZMod p) (MRChecks.Layout.values W j read₀) := by
  have ev := D.receipt_read hn M guard code m₀ event₀ stored draws L
  obtain ⟨⟨_,ok⟩,rfl⟩ := (D.receipt_iff hn M guard _ Z).mp (ev.symm.trans hz)
  refine Submodule.span_induction (p := fun y _ =>
    y j ∈ Submodule.span (ZMod p) (MRChecks.Layout.values W j read₀)) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨g,rfl⟩
    exact guard_generator W fr u j F D guard hn M m₀ event₀ draws hit ok g
  · exact Submodule.zero_mem _
  · exact fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy
  exact fun a _ _ hx => Submodule.smul_mem _ a hx

end QAProbe.Slot
#print axioms QAProbe.Slot.guard_generator
#print axioms QAProbe.Slot.guard_project
