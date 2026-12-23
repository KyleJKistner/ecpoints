import MRField.Release.QAProbeLedgerReference
import MRField.Release.QAProbeLedgerVertices
import MRField.Release.QAProbeLedgerInk

/-! Read off the zero phase of the original stored program from
the two marked representatives of the binary matrix. The actual
reference is based on the extra integral direction at o. -/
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
open MRChecks.Relabel MRField.Arrays QAProbe.Record QAProbe.ReadingPlan
open MRChecks.Tags MRChecks.ReadStep MRChecks.Predicate MRChecks.Patterns MeasureTheory
open scoped MeasureTheory

variable {Γ : Type} {q₀ : MRChecks.Tags.Vertex (Fin l)} (view : d.View)
    {θ : ProbabilityMeasure (Records l Γ (Alphabet P q n))}
    {A' : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ (Alphabet P q n)))}
    {E' : MRChecks.Predicate.Family (Fin l) (Records l Γ (Alphabet P q n))}
    {R : MRChecks.Patterns.Cut A' q₀ E'} (fr : Frame R.aux q₀ view.K)
    (hn : 1 < p^(m+1)) (M : Fin l → Catalogue K)
    (mark : Marking (decorated F hn M) Γ (Alphabet P q n))
    (event₀ : (∀ i, decorated F hn M i) → Prop)
    (draws : Options (decorated F hn M))
local notation "W₀" => view.plan T
local notation "D" => design F P d T view
local notation "Y₀" => SampleFace.matrix fr F hn M draws
local notation "b₀" => SampleFace.first view.K
local notation "b₁" => SampleFace.last (l := l)
local notation "K₁" => insert view.o view.K
local notation "c₀" => SampleFace.first K₁
local notation "u₀" => F.corner Y₀ b₀
local notation "v₀" => F.corner Y₀ b₁
local notation "x₀" => F.corner Y₀ c₀
local notation "Z" => Ink.grid₂ draws fr
local notation "w₀" => Z view.z (b₀ view.z)
local notation "w₁" => Z view.z (b₁ view.z)

theorem away_draw (apart : ∀ i, Function.Injective (F.prime ∘ Y₀ i))
    (extra : Extra F P d T view x₀ v₀) : Nonempty (Away F P d T view u₀ v₀) := by
  have eq : insert (D).z (W₀).J = view.K := insert_erase view.hz
  exact ⟨backward F P d T view u₀ v₀ x₀ extra
    (SampleFace.shift_design fr F D hn M draws eq)
    (SampleFace.other_design fr F D hn M draws eq apart)⟩

theorem phase_draw (code : Question W₀ ↪ ℕ)
    (stored : Stores code ((D).poll hn M (admissible F P d T view)) mark)
    (extra : Extra F P d T view x₀ v₀)
    (equal : (D).reading u₀ v₀ (liftAt F hn M view.z w₁) =
      (D).reading u₀ v₀ (liftAt F hn M view.z w₀)) :
    (mark.rules event₀).record draws ∈
      phase code (phaseTags (W₀).J view.z view.o q₀ fr.a) 0 := by
  have eq : insert (D).z (W₀).J = view.K := insert_erase view.hz
  have fst : w₀ = draws view.z (fr.a view.z) := by
    have e : b₀ view.z = 0 := ite_eq_left view.hz
    exact congrArg (Z view.z) e
  refine phase_of_equal F P d T view hn M q₀ fr.a draws code mark event₀ stored ?_ ?_
  · exact (congrArg (fun z => Extra F P d T view z v₀)
      (SampleFace.old_design fr F D hn M draws eq)).mp extra
  have h := equal.trans (congrArg (fun z => (D).reading u₀ v₀ (liftAt F hn M view.z z)) fst)
  exact (congrArg (fun z => (D).reading z v₀ (liftAt F hn M view.z w₁) =
    (D).reading z v₀ (liftAt F hn M view.z (draws view.z (fr.a view.z))))
    (SampleFace.actual_design fr F D hn M draws eq)).mp h

end QAProbe.Ledger
#print axioms QAProbe.Ledger.away_draw
#print axioms QAProbe.Ledger.phase_draw
