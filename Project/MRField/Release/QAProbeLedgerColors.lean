import MRField.Release.QAProbeLedgerSample
import MRField.Release.QACornerRows
import MRField.Release.QACornerTwoOptions
import MRField.Release.QAProbeSampleMatrix

/-! The panel component of the recorded stain and separation of the
actual drawn primes give the §6 row hypotheses on the shifted box. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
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
local notation "D₀" => modules P l q n w
local notation "c₀" => offset (P w) q d.c false
local notation "c₁" => offset (P w) q d.c true

variable {M N R : ℕ} (ht : t ≤ m) (hn : 1 < p^(m+1)) (menu : Fin l → Menu K (p^(m+1)))
    (label : Character k → Option I) (value : Character k → Bool → SAV.GK k → Trace A p t)
    (j₀ : Fin l) (ref : F.Vertex) (C₀ : Pointers F ht hn menu)
    (Z : Sampling.Uniform.Grid (Sample F hn menu) M) {E : ByOption F}
    (eq : ∀ j a, E j (ChangeLattice.plain F hn menu j (Z j a)) = (C₀ j (Z j a)).D)
    {j : Fin l} {u v : Fin l → Fin M} {J' : Finset (Fin l)}

local notation "Y₀" => unmarkGrid F hn menu Z
local notation "u₀" => unmarkAll F hn menu
local notation "st" => stain F ht hn menu P label value j₀ ref C₀ B N R q
local notation "D" => insert j J'
local notation "atZ" => fun S => fun i => Z i (QAInterp.vertex u v S i)
local notation "z₀" => fun i => Z i (u i)

theorem colors (size : 2 < #D) (same : ∀ S ⊂ D, st (atZ S) = st z₀) :
    QACorner.Rows.Colors F Y₀ u v j J' := by
  refine ⟨size,?_⟩
  intro H hh S hS T hT
  have hs := same S (Finset.ssubset_of_subset_of_ssubset hS hh)
  have he := same T (Finset.ssubset_of_subset_of_ssubset hT hh)
  exact congrArg Prod.fst (hs.trans he.symm)

theorem held_colors (size : 2 < #D) (held : v j = u j)
    (same : ∀ S ⊆ J', st (atZ S) = st z₀) :
    QACorner.Rows.Colors F Y₀ u v j J' := by
  refine colors (q := q) (B := B) (N := N) (R := R) F P ht hn menu label value j₀ ref C₀ Z size ?_
  intro H hh
  have sub : H.erase j ⊆ J' := by
    intro i hi
    exact (mem_insert.mp (hh.1 (mem_of_mem_erase hi))).resolve_left (mem_erase.mp hi).1
  have e : QAInterp.vertex u v H = QAInterp.vertex u v (H.erase j) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [QAInterp.vertex,held]
    simp [QAInterp.vertex,hi]
  refine Eq.trans (congrArg (fun x : Fin l → Fin M => st (fun i => Z i (x i))) e) ?_
  exact same _ sub

variable (Y : F.Matrix 2) (L : Finset (Fin l))

theorem distinct (sub : D ⊆ L) (apart : ∀ i, Function.Injective (F.prime ∘ Y i)) :
    QACorner.Rows.Distinct F Y (SampleFace.first L) SampleFace.last j J' := by
  refine ⟨apart,fun i hi => ?_⟩
  simp [SampleFace.first,SampleFace.last,sub hi]

end QAProbe.Ledger
#print axioms QAProbe.Ledger.colors
#print axioms QAProbe.Ledger.held_colors
#print axioms QAProbe.Ledger.distinct
