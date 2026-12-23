import MRField.Release.QAProbeLedgerProper
import MRField.Release.QAProbeLedgerColors

/-! Simultaneous interpolation on the two boxes of the binary
sample. The enlargement only uses vertices omitting z. -/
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
variable (view : d.View) (a₀ : Fin l → Fin M)
local notation "J₀" => view.K.erase view.z
local notation "O₀" => insert view.o (view.K.erase view.z)
local notation "hold" => Function.update v view.z (a₀ view.z)
local notation "x₀" => fun i => Z i (a₀ i)
local notation "atX" => fun S => fun i => Z i (QAInterp.vertex a₀ v S i)
include eq

theorem two_tables (rule : LabelRule P label value m)
    (clean : ∀ x ∉ s.S, Ambient.Good A p x.resPrime)
    (ok : NormalOptions F ht E)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y₀ i))
    (limited : Ambient.limited A p t (m+1) B R (F.χ (u₀ z₀)))
    (tag : label (F.χ (u₀ z₀)) = some w)
    (other : label (F.χ (u₀ x₀)) = some w)
    (same : ∀ S ⊂ view.K, st (atZ S) = st z₀)
    (held : ∀ S ⊆ O₀, st (atX S) = st x₀)
    (prec : l ≤ N) (large : 2 < #view.K) :
    Nonempty (Tables F P d view.z ht E Y₀ u v J₀ N) ∧
    Nonempty (Tables F P d view.z ht E Y₀ a₀ hold O₀ N) ∧
    QACorner.Rows.Colors F Y₀ u v view.z J₀ := by
  have bound (S : Finset (Fin l)) : #S ≤ N := by
    exact (show #S ≤ l by simpa using card_le_univ S).trans prec
  have size : 2 < #(insert view.z J₀) := by rwa [insert_erase view.hz]
  have same₀ : ∀ S ⊂ insert view.z J₀, st (atZ S) = st z₀ := by
    rwa [insert_erase view.hz]
  have make := QAInterp.Sampled.produce F ht hn menu P label value j₀ ref C₀ Z
    eq apart u v (u₀ z₀) rule clean limited ok tag same₀ view.z_out (bound _) d.c
  have out : view.z ∉ O₀ := by simp [view.different]
  have extra := QAInterp.Sampled.old_produce F ht hn menu P label value j₀ ref C₀ Z
    eq apart a₀ v (u₀ z₀) rule clean limited ok other held out (bound _) d.c
  exact ⟨⟨⟨(make false).some,(make true).some⟩⟩,⟨⟨(extra false).some,(extra true).some⟩⟩,
    colors F P ht hn menu label value j₀ ref C₀ Z size same₀⟩

end QAProbe.Ledger
#print axioms QAProbe.Ledger.two_tables
