import MRField.Release.QAProbeLedgerSwitch
import MRField.Release.QAProbeRelabel
import MRField.Release.QAProbeWorkingAgree

/-! A separated three-option sample supplies both the entire
old archive and the active-slot integrality guard. The action
and its realization may use a different top twist in each box.
The finite test and the old readings stay fixed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 11000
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

open MRScout MRScout.Tower MRScout.Scalar MRField.Orbit
open MRScout.Reduction QACorner Inflation


variable (view : d.View) (ht : t ≤ m) {M : ℕ} (N : ℕ) (E : ByOption F)
    (Y : F.Matrix M) (u : Fin l → Fin M) (cols : Fin 3 → F.Vertex)
local notation "W₀" => view.plan T
local notation "D" => design F P d T view
local notation "D'" => Design.withMarks (design F P d T view) (backwards E)

structure Triple : Prop where
  odd : Odd p
  reserve : badPlaces A p ⊆ s.S
  marks : NormalOptions F ht E
  apart : ∀ i, Function.Injective (F.prime ∘ Y i)
  sep : Apart F (view.plan T) cols
  listed : ∀ b i, ∃ w, cols b i = Y i w
  anchor : F.corner Y u = cols 0
  prec : l+q ≤ N
  depth : Depth P d
  norm : ∀ i, i = view.z ∨ endsAt (view.plan T).s.l i ∨ endsAt (view.plan T).s.r i →
    Normal F P d E N (cols 0) i

structure Old (b₀ : Boxes (view.plan T)) where
  v : Fin l → Fin M
  same : ∀ j ∈ (view.plan T).J, F.corner Y v j = Panel.alternative F (view.plan T) cols b₀ j
  lifts : Lifts P d T
  form : (lifts.shape view ht).Form
  pair : lifts.Pair (E := E) (Y := Y) (u := u) (v := v) (N := N) view ht
  extra : Away F P d T view (F.corner Y u) (F.corner Y v)
  actions : (lifts.shape view ht).Actions form F Y u v
  retained : pair.Retained actions

variable {F P d T view ht N E Y u cols}
variable (H : Triple F P d T view ht N E Y u cols)

theorem Old.submit {b₀ : Boxes (view.plan T)} (O : Old F P d T view ht N E Y u cols b₀)
    (H : Triple F P d T view ht N E Y u cols) :
    Nonempty ((D').Row cols b₀) := by
  have hz := H.norm view.z (.inl rfl)
  rw [← H.anchor] at hz
  have src := O.pair.source_at O.actions H.depth H.apart H.prec H.reserve H.marks hz
    O.extra H.odd O.retained
  let Q := O.pair.box O.actions src
  refine Design.submit («D» := D') (cols := cols) Q b₀ H.anchor O.same ?_ ?_ ?_
  · exact O.pair.left O.actions cols b₀ H.anchor O.same H.marks H.sep H.reserve
  · exact O.pair.right O.actions cols b₀ H.anchor O.same H.marks H.sep H.reserve
  exact O.pair.ends cols H.anchor Q H.depth H.apart H.prec H.listed (fun i h => H.norm i (.inr h))

theorem Old.fit {b₀ : Boxes (view.plan T)} (O : Old F P d T view ht N E Y u cols b₀)
    (anchor : F.corner Y u = cols 0)
    {I : Finset (Fin l)} (hi : I ⊆ (W₀).s.cells) :
    fits F P d T (cols 0) (slotAlt F cols (cut b₀.2 I)) I := by
  have sub : I ⊆ (W₀).J := fun _ h => (mem_sdiff.mp (hi h)).1
  have ss := Shape.proper view.z_out sub
  have h := O.pair.tables.fit T ss (O.pair.inside _ ss)
  rw [anchor] at h
  have same : ∀ i ∈ I, F.corner Y O.v i = slotAlt F cols (cut b₀.2 I) i :=
    fun i e => (O.same i (sub e)).trans (cut_agree F W₀ cols b₀ hi i e)
  exact ⟨h.1.agree _ same,h.2.agree _ same⟩

namespace Triple
variable (old : ∀ b₀, Nonempty (Old F P d T view ht N E Y u cols b₀))
include H old

theorem possible : (D).possible cols :=
  ⟨backwards E,fun b₀ => (old b₀).some.submit H⟩

theorem guard : admissible F P d T view cols := by
  rintro _ ⟨b₀,I,hI,rfl⟩
  rw [cut_indices W₀ b₀ hI]
  exact (old (bits (W₀).s.pads ∅,b₀)).some.fit H.anchor hI

theorem feasible : (D).possible cols ∧ admissible F P d T view cols :=
  ⟨H.possible old,H.guard old⟩

theorem valid : (D).flexible.Valid ((D).number cols (H.possible old)) :=
  (D).valid_flexible _

end Triple
end QAProbe.Ledger
#print axioms QAProbe.Ledger.Old.submit
#print axioms QAProbe.Ledger.Old.fit
#print axioms QAProbe.Ledger.Triple.possible
#print axioms QAProbe.Ledger.Triple.guard
#print axioms QAProbe.Ledger.Triple.feasible
#print axioms QAProbe.Ledger.Triple.valid
