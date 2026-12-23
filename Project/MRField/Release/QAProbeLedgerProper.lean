import MRField.Release.QAProbeLedgerSample
import MRField.Release.QAProbeLedgerFlags
import MRField.Release.QAProbeLedgerExtra
import MRField.Release.QAInterpSampleSwitch

/-! A sample with the selected paint and seen flags on the ordinary
box and its one-step enlargement gives the two integral old tables
and the extra displacement. No flag through z is needed. -/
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

variable {boundAt : F.Vertex} (test : ℕ → List (Sigma (Sample F hn menu)) → Bool)
    (rule : LabelRule P label value m)
    (clean : ∀ x ∉ s.S, Ambient.Good A p x.resPrime)
    (ok : NormalOptions F ht E)
    (apart : ∀ i, Function.Injective (F.prime ∘ unmarkGrid F hn menu Z i))

local notation "m₀" => register P (fun y => F.χ (unmarkAll F hn menu y))
  (stain F ht hn menu P label value j₀ ref C₀ B N R q) test m B q n
local notation "v₀" => fun i => Z i (v i)
include eq rule clean ok apart T

theorem proper (limited : Ambient.limited A p t (m+1) B R (F.χ boundAt))
    (tag : label (F.χ (u₀ z₀)) = some w)
    (held : v j = u j)
    (same : ∀ S ⊆ J', st (atZ S) = st z₀)
    (seen : ∀ S ⊆ J', (m₀).value S z₀ (fun i => Z i.val (v i.val)) ∈ d.T S)
    (front : ↑J' ⊆ d.B)
    (out : j ∉ J') (prec : l ≤ N) :
    ∃ Z' : Tables F P d j ht E Y₀ u v J' N, ∀ H ⊂ D, Z'.Inside H := by
  have he : Function.update v j (u j) = v := by
    funext i
    by_cases h : i = j
    · subst i
      simp [held]
    simp [h]
  have bound : #D ≤ l := by simpa using card_le_univ D
  have make := QAInterp.Sampled.old_produce F ht hn menu P label value j₀ ref C₀ Z
    eq apart u v boundAt rule clean limited ok tag same out (bound.trans prec) d.c
  rw [he] at make
  let Z' : Tables F P d j ht E Y₀ u v J' N := ⟨(make false).some,(make true).some⟩
  exact ⟨Z',Z'.all_held T (ChangeLattice.plain F hn menu) st test z₀ v₀ held rfl
    (fun _ _ => rfl) front seen⟩

variable (view : d.View)
local notation "J₀" => view.K.erase view.z
local notation "O₀" => insert view.o (view.K.erase view.z)

theorem enlarged (limited : Ambient.limited A p t (m+1) B R (F.χ boundAt))
    (tag : label (F.χ (u₀ z₀)) = some w)
    (held : v view.z = u view.z)
    (same : ∀ S ⊆ O₀, st (atZ S) = st z₀)
    (seen : ∀ S ⊆ O₀, (m₀).value S z₀ (fun i => Z i.val (v i.val)) ∈ d.T S)
    (prec : l ≤ N) :
    (∃ Z' : Tables F P d view.z ht E Y₀ u v J₀ N,
      ∀ H ⊂ insert view.z J₀, Z'.Inside H) ∧
    Extra F P d T view (F.corner Y₀ u) (F.corner Y₀ v) := by
  have sub : J₀ ⊆ O₀ := subset_insert _ _
  have front : ↑(O₀) ⊆ d.B := fun _ h =>
    view.front (insert_subset_insert view.o (erase_subset _ _) h)
  have out : view.z ∉ O₀ := by simp [view.different]
  refine ⟨proper F P d T ht hn menu label value j₀ ref C₀ Z eq test rule clean ok apart
    limited tag held (fun _ h => same _ (h.trans sub)) (fun _ h => seen _ (h.trans sub))
    (fun _ h => front (sub h)) view.z_out prec,?_⟩
  obtain ⟨Z',inside⟩ := proper F P d T ht hn menu label value j₀ ref C₀ Z eq test rule clean ok apart
    limited tag held same seen front out prec
  exact extra_of_inside F P d T view Z' (fun _ h => inside _ (Shape.proper out h))

end QAProbe.Ledger
#print axioms QAProbe.Ledger.proper
#print axioms QAProbe.Ledger.enlarged
