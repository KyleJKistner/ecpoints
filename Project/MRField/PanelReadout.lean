import MRField.PanelLists
import MRField.Release.QAInterpLabelRule

/-! # Read the two trace components using the lists selected at bounded index -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8600
namespace MRField.ChangeLattice
open QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Interpolation
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] {p m t l M n d B R : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (ref : F.Vertex) (E : ByOption F)
  {I : Type} {parts : I → Bool → QADuality.Piece A p t}
  (label : Character k → Option I) (value : Character k → Bool → SAV.GK k → Trace A p t)
  (Y : F.Matrix M) (u v : Fin l → Fin M) (J' : Finset (Fin l))
local notation "G₀" => matrixGrid F j ht Y
local notation "D" => insert j J'
local notation "π" => Coeff.pi p t
local notation "D₀" => patch (tameMarks k) F E Y
local notation "τ" => atMarks D₀ F Y
local notation "χ₀" => fun S => F.χ (F.corner Y (vertex u v S))


def stamp (B n d : ℕ) (z : F.Vertex) (θ : Fin l → SAV.GK k) :
    Option I × Paired A p t n l d :=
  (label (F.χ z), fun b =>
    (fun a => Submodule.Quotient.mk (value (F.χ z) b (θ a)),
     fun a => Submodule.Quotient.mk (value (F.χ z) b (picked F j ht ref b B d a))))

theorem stamp_eq (j' : Fin l) (ref' : F.Vertex) :
    stamp F j ht ref label value B n d = stamp F j' ht ref' label value B n d := by
  unfold stamp
  simp_rw [picked_eq F j ht ref _ j' ref' B d]

def byStamp (B n d : ℕ) (z : F.Vertex) :=
  stamp F j ht ref label value B n d z (fun i => (E i (z i)).τ (F.prime (z i)))

theorem stamp_patch (apart : ∀ i, Function.Injective (F.prime ∘ Y i)) (B n d : ℕ)
    (w : Fin l → Fin M) :
    markedLabel label value τ (fun b => picked F j ht ref b B d) n w ((G₀).χ w) =
      byStamp F j ht ref E label value B n d (F.corner Y w) := by
  refine Prod.ext rfl (funext fun b => Prod.ext ?_ rfl)
  funext i
  change Submodule.Quotient.mk (value _ b ((D₀).τ (F.prime (Y i (w i))))) = _
  rw [patch_tau _ F E Y apart]
  rfl

variable {F j ht ref E label value Y u v J'}
  (rule : LabelRule parts label value m)

structure UniformRead (B n d : ℕ) (id₀ : I) : Prop where
  apart : ∀ i, Function.Injective (F.prime ∘ Y i)
  tagged : label (χ₀ ∅) = some id₀
  mono : ∀ S ⊂ insert j J',
    byStamp F j ht ref E label value B n d (F.corner Y (vertex u v S)) =
    byStamp F j ht ref E label value B n d (F.corner Y (vertex u v ∅))

namespace UniformRead
variable {id₀ : I} (L : UniformRead (F := F) (j := j) (ht := ht) (ref := ref) (E := E)
    (label := label) (value := value) (Y := Y) (u := u) (v := v) (J' := J') B n d id₀)
include L

theorem same (S : Finset (Fin l)) (h : S ⊂ D) : label (χ₀ S) = some id₀ :=
  (congrArg Prod.fst (L.mono S h)).trans L.tagged

include rule in
theorem reads (b : Bool) (H : Finset (Fin l)) (hh : H ⊂ D) :
    QAInterp.Mono (T := ↥(parts id₀ b).lattice) π τ (picked F j ht ref b B d) u v H
      ((parts id₀ b).values b G₀ u v) n := by
  intro S hs T hh'
  have hS := Finset.ssubset_of_subset_of_ssubset hs hh
  have hT := Finset.ssubset_of_subset_of_ssubset hh' hh
  have ht₀ := stamp_patch F j ht ref E label value Y L.apart B n d
  exact rule.read τ (fun b => picked F j ht ref b B d) (L.same S hS)
    ((ht₀ (vertex u v S)).trans ((L.mono S hS).trans
      ((L.mono T hT).symm.trans (ht₀ (vertex u v T)).symm))) b

end UniformRead
end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.stamp_eq
#print axioms MRField.ChangeLattice.stamp_patch
#print axioms MRField.ChangeLattice.UniformRead.reads
