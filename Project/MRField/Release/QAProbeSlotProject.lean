import MRField.Release.QAProbeSlotCopies
import MRField.Release.QAProbeWorkingFlags

/-! A decoded report projects to each face of the actual grid.
The inactive coordinates are zero. This holds on every finite draw,
even a draw with collisions. -/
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
    {S : Shape A m t W} (T : Sheets S) (F : r.Panel e.event) (E₀ : ByOption F)
    (hn : 1 < p^(m+1)) (M : Fin l → Catalogue K) (code : Question W ↪ ℕ)
    (m₀ : Marking (decorated F hn M) Γ Λ)
    (event₀ : (∀ i, decorated F hn M i) → Prop)
    (draws : Options (decorated F hn M))

local notation "L" => data fr W u
local notation "D" => T.design F E₀
local notation "cols" => forget F hn M (get L draws)
local notation "H" => j.image Prod.fst
local notation "ω" => Rules.record (Marking.rules m₀ event₀) draws
local notation "read₀" => flags l Γ Λ (MRChecks.Layout.support W j) (start W fr) (choose q u j) ω
local notation "A₀" => upper F hn M (start W fr) draws
local notation "A₁" => upper F hn M (choose q u j) draws

theorem alt_choice (act : active W j) (i : Fin l) (hi : i ∈ H) :
    slotAlt F cols j i = (A₁) i := by
  have mem : i ∈ W.J := sub W j (by rw [MRChecks.Layout.support,ite_eq_left act]; exact hi)
  by_cases h : (i,true) ∈ j <;>
    simp [slotAlt,choose,QAProbe.Slot.bit,QAProbe.ReadingPlan.upper,forget,Record.get,data,
      oldTags,alt,h,mem]

variable (dec : T.Decodes F E₀ hn M m₀)
include dec

theorem projects_generator (exact₀ : T.Exact F cols)
    (g : GK (Arch.number k)) :
    (D).joint cols g j ∈ Submodule.span (ZMod p) (MRChecks.Layout.values W j read₀) := by
  by_cases act : active W j
  · rw [Design.joint,ite_eq_left act]
    apply Submodule.subset_span
    rw [MRChecks.Layout.values,ite_eq_left act,dec event₀ draws,MRChecks.Layout.support,ite_eq_left act]
    rw [← T.readings_agree F E₀ H (A₀) (slotAlt F cols j) (A₁)
      (alt_choice W fr u j F hn M draws act)]
    exact ⟨exact₀ j act,g,rfl⟩
  rw [Design.joint,ite_eq_right act]
  exact Submodule.zero_mem _

include dec in
theorem project (stored : Stores code (T.ask F E₀ hn M) m₀)
    (Z : Observation W) (readZ : read fr code u ω = some Z)
    (y : MRChecks.Layout.Vector W) (hy : y ∈ Z) :
    y j ∈ Submodule.span (ZMod p) (MRChecks.Layout.values W j read₀) := by
  have ev := T.reported F E₀ hn M code m₀ event₀ stored draws L
  obtain ⟨_,rfl,exact₀⟩ := (T.seen_some F E₀ hn M _ Z).mp (ev.symm.trans readZ)
  refine Submodule.span_induction (p := fun y _ =>
    y j ∈ Submodule.span (ZMod p) (MRChecks.Layout.values W j read₀)) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨g,rfl⟩
    exact projects_generator W fr u j T F E₀ hn M m₀ event₀ draws dec exact₀ g
  · exact Submodule.zero_mem _
  · exact fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy
  exact fun a _ _ hx => Submodule.smul_mem _ a hx

end QAProbe.Slot
#print axioms QAProbe.Slot.alt_choice
#print axioms QAProbe.Slot.projects_generator
#print axioms QAProbe.Slot.project
