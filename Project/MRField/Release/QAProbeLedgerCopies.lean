import MRField.Release.QAProbeLedgerBook
import MRField.Release.QAProbeFitDelta
import MRField.Release.QAProbeSlotRaw
import MRField.Release.QAProbeWorkingAgree

/-! The guard on the copied old reports implies integrality on
the moved flag. No marked-grid hypothesis about the new slot and
no flag for the moved base is required. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8200
namespace QAProbe.Ledger
open MRField MRField.Sampling MRField.Phase QAInterp MRField.ChangeLattice
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical
open QAProbe.Native QAProbe.Panel MRChecks.Power
attribute [local instance 5000] pieceAdd pieceModule

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event) {Λ : Type} {W : Plan p l Λ}

local notation "π" => Coeff.pi p t
open MRField.Sampling.Series.Window
variable {I : Type} {q n B : ℕ} (P : I → Bool → QADuality.Piece A p t)
    {w : I} (d : trials P l q n B w) (T : d.Test p)
open MRChecks.Differences MRChecks.Replacement MRChecks.Relabel
variable (view : d.View) (q₀ u : MRChecks.Tags.Vertex (Fin l)) (x₀ : F.Vertex)
    (b₀ : ∀ i, Bool → Bool → F.OptionAt i) (j : Slots l)
local notation "W₀" => view.plan T
local notation "D" => design F P d T view
local notation "N" => Slot.node q₀ u x₀ b₀ j
local notation "Y₀" => Slot.copies q₀ u x₀ b₀
local notation "H" => j.image Prod.fst
local notation "J₀" => Finset.toList (Slot.tags q₀ u j)
local notation "A₀" => lift (lo (ι := Fin l))
local notation "A₁" => lift (hi (ι := Fin l))

variable (act : active (view.plan T) j)
    (old : ∀ z ∈ corners lo hi (Slot.tags q₀ u j).toList,
      admissible F P d T view (Slot.copies q₀ u x₀ b₀ z))

include act old

theorem copy_fit (z : Tag (Fin l) → Bool) (hz : z ∈ corners lo hi J₀) :
    fits F P d T x₀ (N (lift z)) H := by
  have fit := old z hz j act
  have same : ∀ i ∈ H, slotAlt F (Y₀ z) j i = N (lift z) i :=
    fun i h => (Slot.alternative q₀ u x₀ b₀ j z i h).symm
  exact ⟨fit.1.agree _ same,fit.2.agree _ same⟩

theorem moved_fit : fits F P d T (N A₀) (N A₁) H := by
  have copies := copy_fit F P d T view q₀ u x₀ b₀ j act old
  have order := (Slot.tags q₀ u j).nodup_toList
  have h₀ := Slot.base q₀ u x₀ b₀ j
  have back : ∀ z ∈ corners lo hi J₀,
      fits F P d T (N (fun _ => none)) (N (lift z)) H := by
    rw [h₀]
    exact copies
  exact ⟨(primal F P d T).reanchor J₀ H N order (Slot.node_delta q₀ u x₀ b₀ act)
    lo hi (fun z h => (back z h).1),
    (dual F P d T).reanchor J₀ H N order (Slot.node_delta q₀ u x₀ b₀ act)
      lo hi (fun z h => (back z h).2)⟩

theorem raw (g : GK (Arch.number k)) (Z : Observation W₀)
    (sub : ∀ z ∈ corners lo hi J₀, (D).span (Y₀ z) ≤ Z) :
    Nonempty (MRChecks.Replacement.Raw (Slot.tags q₀ u) Z j ((D).val (N A₀) (N A₁) g H)) :=
  ⟨Slot.raw q₀ u x₀ b₀ j g (clear₀ F P d T) (clear₁ F P d T) D
    (fun _ _ _ _ => rfl) act Z sub (copy_fit F P d T view q₀ u x₀ b₀ j act old)
    (moved_fit F P d T view q₀ u x₀ b₀ j act old)⟩

end QAProbe.Ledger
#print axioms QAProbe.Ledger.copy_fit
#print axioms QAProbe.Ledger.moved_fit
#print axioms QAProbe.Ledger.raw
