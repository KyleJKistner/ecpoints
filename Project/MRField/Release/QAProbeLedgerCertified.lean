import MRField.Release.QAProbeLedgerSurface
import MRField.Release.QAProbeLedgerExtra
import MRField.Release.QAProbeWorkingAgree

/-! The observed reversed flags suffice on every proper shifted
face and every enlarged face avoiding z. Recover the extra integrality
at the true top option even though the enlarged cut holds z fixed. -/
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
    (paint : (∀ i, decorated F hn M i) → Γ)
    (test : ℕ → List (Sigma (decorated F hn M)) → Bool)
    (event₀ : (∀ i, decorated F hn M i) → Prop)
    (draws : Options (decorated F hn M))
local notation "strip" => fun i => F.unmark hn i (Catalogue.marks F (M i))
local notation "mark" => register P (fun z => F.χ (plain F strip z)) paint test m B q n
local notation "ω" => Rules.record (Marking.rules mark event₀) draws
local notation "Y₀" => SampleFace.matrix fr F hn M draws
local notation "A₁" => QAProbe.ReadingPlan.upper F hn M q₀ draws

local notation "J₀" => view.K.erase view.z
local notation "O₀" => insert view.o (view.K.erase view.z)
local notation "b₀" => SampleFace.first view.K
local notation "b₁" => SampleFace.last (l := l)
local notation "K₁" => insert view.o view.K
local notation "c₀" => SampleFace.first K₁
local notation "c₁" => Function.update b₁ view.z (c₀ view.z)

variable {N : ℕ} {ht : t ≤ m} {E : ByOption F}

include T in
theorem shifted_inside (Z : Tables F P d view.z ht E Y₀ b₀ b₁ J₀ N)
    (ok : ω ∈ Marked.good fr)
    (eq : d.T = seen (flags l Γ (Alphabet P q n)) R) :
    ∀ H ⊂ insert view.z J₀, Z.Inside H := by
  intro H hh
  have he : H ⊂ view.K := by rwa [insert_erase view.hz] at hh
  have miss : ∃ i ∈ view.K, i ∉ H := by
    by_contra! h
    exact he.2 h
  exact surface F P d T fr hn M paint test event₀ draws view.K Z hh ok eq
    (Subset.refl _) (subset_insert _ _) he.1 miss
    (fun _ h => view.front (mem_insert_of_mem (he.1 h))) (fun _ _ => rfl)

theorem extra_inside (Z : Tables F P d view.z ht E Y₀ c₀ c₁ O₀ N)
    (ho : fr.o = view.o) (ok : ω ∈ Marked.good fr)
    (eq : d.T = seen (flags l Γ (Alphabet P q n)) R) :
    Extra F P d T view (F.corner Y₀ c₀) (F.corner Y₀ b₁) := by
  have out : view.z ∉ O₀ := by simp [view.different]
  have high : K₁ ⊆ insert fr.o view.K := by rw [ho]
  have agree : ∀ i ∈ O₀, c₁ i = 1 := by
    intro i hi
    have ne : i ≠ view.z := fun e => out (e ▸ hi)
    exact Function.update_of_ne ne _ _
  have mem : ∀ H ⊆ O₀, Z.Inside H := by
    intro H hH
    have sub : H ⊆ K₁ := hH.trans (insert_subset_insert _ (erase_subset _ _))
    exact surface F P d T fr hn M paint test event₀ draws K₁ Z (Shape.proper out hH)
      ok eq (subset_insert _ _) high sub ⟨_,view.hz,fun h => out (hH h)⟩
      (fun _ h => view.front (sub h)) (fun i h => agree i (hH h))
  intro H hH
  have h := extra_of_inside F P d T view Z mem H hH
  have up : ∀ i ∈ insert view.o H, F.corner Y₀ c₁ i = F.corner Y₀ b₁ i :=
    fun i hi => congrArg (Y₀ i) (agree i (insert_subset_insert _ hH hi))
  exact ⟨h.1.agree _ up,h.2.agree _ up⟩

end QAProbe.Ledger
#print axioms QAProbe.Ledger.shifted_inside
#print axioms QAProbe.Ledger.extra_inside
