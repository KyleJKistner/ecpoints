import MRField.Release.QAProbeSlotPatch
import MRField.Release.QAProbeSlotRaw
import MRField.Release.QAProbeWorkingFlags

/-! Reading all the copies of a displaced vertex on one marked draw.
Every copied triple is realized by independent alterations of the two
alternative columns. Its repointed slot has exactly the requested lower
vertex and the requested upper entries on its support. -/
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

def changes (i : Fin l) (b c : Bool) : F.OptionAt i :=
  F.unmark hn i (Catalogue.marks F (M i)) (draws i (alternativeIndex W fr u j n v a i b c))

local notation "B" => changes W fr u j n v a F hn M draws
local notation "N" => node q u w B j

theorem copied (hu : Disjoint (keep fr) (MRChecks.Predicate.tags u)) (z : Tag (Fin l) → Bool) :
    forget F hn M (get (replace L Y n (corner W u j v a z (q := q))) draws) =
      copies q u w B z := by
  funext d i
  let f := fun t => F.unmark hn i (Catalogue.marks F (M i)) (draws i t)
  fin_cases d
  · exact congrArg f (congrFun (root_eq W fr u j n v a z hu) i)
  · exact congrArg f (alternative_eq W fr u j n v a z i false)
  exact congrArg f (alternative_eq W fr u j n v a z i true)

variable (act : active W j)
include act
theorem bottom : N (lift lo) = upper F hn M v draws := by
  funext i
  have e : MRChecks.Layout.support W j = H := ite_eq_left act
  by_cases h : i ∈ H
  · rw [node,ite_eq_left h]
    exact congrArg (fun t => F.unmark hn i (Catalogue.marks F (M i)) (draws i t))
      (endpoint W fr u j n v a i (e.symm ▸ h) false)
  rw [node,ite_eq_right h]
  exact congrArg (fun t => F.unmark hn i (Catalogue.marks F (M i)) (draws i t))
    (root_out W fr u j n v i (fun hi => h (e ▸ hi)))

theorem top (i : Fin l) (h : i ∈ H) : N (lift hi) i = upper F hn M a draws i := by
  have e : MRChecks.Layout.support W j = H := ite_eq_left act
  rw [node,ite_eq_left h]
  exact congrArg (fun t => F.unmark hn i (Catalogue.marks F (M i)) (draws i t))
    (endpoint W fr u j n v a i (e.symm ▸ h) true)

end QAProbe.Slot
#print axioms QAProbe.Slot.copied
#print axioms QAProbe.Slot.bottom
#print axioms QAProbe.Slot.top
