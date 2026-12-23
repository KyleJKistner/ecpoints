import MRField.Release.QAProbeWorkingRow
import MRField.Release.QAProbeWorkingReport
import MRField.Release.QAProbeWorkingAgree

/-! Passing the old arithmetic also certifies that the joint
observation can be copied in the integral lattice at every active slot. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 6200
namespace QAProbe.Native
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
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

open Panel
local notation "G₀" => GK (Arch.number k)

open MRChecks.Power MRChecks.Raw
namespace Sheets
variable {S : Shape A m t W} {T : Sheets S} {R : S.Form}
    {E : ByOption F} {M : ℕ} {Y : F.Matrix M} {cols : Fin 3 → F.Vertex}
    {u : Fin l → Fin M} {n q : ℕ}
    (H : T.Triple F E Y cols u n q) (old : ∀ d, Nonempty (T.Old R F E Y cols u n d))

include H old
theorem Triple.exact : T.Exact F cols := by
  rintro j ⟨c,I,hI,rfl⟩
  let d : Boxes W := (fun _ => false,c)
  obtain ⟨B⟩ := old d
  have sub : I ⊆ W.J := hI.trans sdiff_subset
  have fit := B.pair.integrable I (Shape.proper S.z_out sub)
  rw [H.anchor] at fit
  rw [cut_indices W c hI]
  exact fit.agree _ (fun i hi => (B.same i (sub hi)).trans (cut_agree F W cols d hI i hi))

open QAProbe.ReadingPlan MRField.Arrays
theorem Triple.seen (hn : 1 < p^(m+1)) (M : Fin l → Catalogue K)
    (w : Record.Triple (decorated F hn M)) (he : forget F hn M w = cols) :
    T.seen F E hn M w = some ((T.design F E).span cols) := by
  rw [T.seen_some F E hn M,he]
  exact ⟨H.eligible old,rfl,H.exact old⟩

end Sheets
end QAProbe.Native
#print axioms QAProbe.Native.Sheets.Triple.exact
#print axioms QAProbe.Native.Sheets.Triple.seen
