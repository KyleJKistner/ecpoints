import MRField.Release.QAProbeLedgerSites
import MRField.Release.QACornerRows
import MRField.Release.QACornerTwoOptions
import MRField.Release.QACornerArrangement

/-! For an old report the direction z is held. The §6 distinctness
test is required only in J, since neither of the z primes occurs
in the support of the old primitive. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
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

namespace Design
open QACorner.Rows
variable (D : Design F W) {M : ℕ} (Y : F.Matrix M) (u v : Fin l → Fin M)
local notation "S" => D.sites (F.corner Y u) (F.corner Y v)

open QACorner MRField.Orbit
variable (ht : t ≤ m)
local notation "L" => insert D.z W.J
local notation "η" => atVertex (matrixGrid F D.z ht Y) u v false
local notation "row₀" => QACorner.Rows.row F Y u v

theorem classify {n : ℕ} (ready : Ready A s n)
    (apart : ∀ a, Function.Injective (F.prime ∘ Y a))
    (changes : ∀ a ∈ W.J, u a ≠ v a)
    (colors : QACorner.Rows.Colors F Y u v D.z W.J) (w : ↥S) :
    ConstantAt D.z W.J η (standard w.val) ∨
      ∃ a ∈ W.J, Moving A D.z W.J η n (standard w.val) a := by
  have atPlace := Point.standard_place w.val
  have moving (a : Fin l) (ha : a ∈ W.J)
      (here : F.prime (Y a (u a)) = w.val ∨ F.prime (Y a (v a)) = w.val) :
      Moving A D.z W.J η n (standard w.val) a := by
    have mem : a ∈ L := mem_insert_of_mem ha
    have diff : F.prime (row₀ ∅ a) ≠ F.prime (row₀ L a) := by
      intro h
      have eq : QAInterp.vertex u v ∅ a = QAInterp.vertex u v L a := apart a h
      exact changes a ha (by simpa [QAInterp.vertex,mem] using eq)
    rcases here with e|e
    · have site : Point.place k (standard w.val) = F.prime (row₀ ∅ a) := by
        simpa [QACorner.Rows.row,Experiment.Axes.Panel.corner,QAInterp.vertex] using atPlace.trans e.symm
      obtain ⟨g,act⟩ := at_option (z := D.z) ht ready a ∅ L _ site diff
      exact ⟨varies ht colors (empty_subset _) a mem _ site,g,.inl act⟩
    have site : Point.place k (standard w.val) = F.prime (row₀ L a) := by
      simpa [QACorner.Rows.row,Experiment.Axes.Panel.corner,QAInterp.vertex,mem] using atPlace.trans e.symm
    obtain ⟨g,act⟩ := at_option (z := D.z) ht ready a L ∅ _ site diff.symm
    exact ⟨varies ht colors (Subset.refl _) a mem _ site,g,.inr act⟩
  rcases w.property with fixed | ⟨a,hz,_,e⟩ | ⟨a,ha,e⟩
  · exact .inl (reserved F Y u v D.z W.J ht _ (atPlace.symm ▸ fixed))
  · by_cases ha : a ∈ W.J
    · exact .inr ⟨a,ha,moving a ha (.inl e)⟩
    have out : a ∉ L := by simp [hz,ha]
    refine .inl (unchanged ht colors a out _ ?_)
    simpa [QACorner.Rows.row,Experiment.Axes.Panel.corner,QAInterp.vertex] using atPlace.trans e.symm
  exact .inr ⟨a,ha,moving a ha (.inr e)⟩

end Design
end QAProbe.Native
#print axioms QAProbe.Native.Design.classify
