import MRField.Release.QAProbeLedgerReverse
import MRField.Release.QAProbeSampleMatrix

/-! Pull the oriented flags on the two-mark surface through the
actual register. They give membership in both scored lattices, even
though every face was recorded in the reverse orientation. -/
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

variable {Γ : Type} {q₀ : MRChecks.Tags.Vertex (Fin l)} {I₀ : Finset (Fin l)}
    {θ : ProbabilityMeasure (Records l Γ (Alphabet P q n))}
    {A' : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ (Alphabet P q n)))}
    {E' : MRChecks.Predicate.Family (Fin l) (Records l Γ (Alphabet P q n))}
    {R : MRChecks.Patterns.Cut A' q₀ E'} (fr : Frame R.aux q₀ I₀)
    (hn : 1 < p^(m+1)) (M : Fin l → Catalogue K)
    (paint : (∀ i, decorated F hn M i) → Γ)
    (test : ℕ → List (Sigma (decorated F hn M)) → Bool)
    (event₀ : (∀ i, decorated F hn M i) → Prop)
    (draws : Options (decorated F hn M))
local notation "strip" => fun i => F.unmark hn i (Catalogue.marks F (M i))
local notation "mark" => register P (fun z => F.χ (plain F strip z)) paint test m B q n
local notation "ω" => Rules.record (Marking.rules mark event₀) draws
local notation "Y₀" => SampleFace.matrix fr F hn M draws
local notation "A₁" => QAProbe.ReadingPlan.upper F hn M q₀ draws

variable {j : Fin l} {J' : Finset (Fin l)} {N : ℕ} {ht : t ≤ m} {E : ByOption F}
    {v : Fin l → Fin 2} (K₀ : Finset (Fin l))
    (Z : Tables F P d j ht E (SampleFace.matrix fr F hn M draws) (SampleFace.first K₀) v J' N)

include T in
theorem surface {H : Finset (Fin l)} (hh : H ⊂ insert j J')
    (ok : ω ∈ Marked.good fr)
    (eq : d.T = seen (flags l Γ (Alphabet P q n)) R)
    (low : I₀ ⊆ K₀) (high : K₀ ⊆ insert fr.o I₀)
    (sub : H ⊆ K₀) (miss : ∃ i ∈ I₀, i ∉ H)
    (front : ↑H ⊆ d.B) (endAt : ∀ i ∈ H, v i = 1) :
    Z.Inside H := by
  have seen₀ := SampleFace.flag fr K₀ H low high sub miss ok
  rw [← eq] at seen₀
  refine Z.backwards T strip paint test hh
    (atPoint (decorated F hn M) (MRChecks.Patch.corner (MRChecks.Patch.corner q₀ fr.a K₀) q₀ H) draws)
    (atPoint (decorated F hn M) fr.a draws) ?_ ?_ front seen₀
  · refine (SampleFace.moved fr F hn M draws H K₀).symm.trans ?_
    funext i
    by_cases hi : i ∈ H
    · simp only [Panel.face,ite_eq_left hi]
      rw [show F.corner Y₀ v i = Y₀ i (v i) from rfl,endAt i hi]
      rfl
    simp [Panel.face,hi]
  exact SampleFace.anchored fr F hn M draws H K₀ sub

end QAProbe.Ledger
#print axioms QAProbe.Ledger.surface
