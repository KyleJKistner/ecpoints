import MRField.Release.QAInterpAtMarks
import MRField.Release.QAInterpPatch
import MRField.Release.ScoutHostPanel

/-! # Matching the chosen point of each prime sample with a normalized inertia reading -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8600
namespace MRField.ChangeLattice
open QAInterp
open OAI.NumberTheory.Transcendence.Arith.Local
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
  (ht : t ≤ m) (hn : 1 < p^(m+1)) (menu : Fin l → Menu K (p^(m+1)))
open MRScout.Orientation


theorem lift_option {j : Fin l} (w : F.OptionAt j) (u : QACorner.Point)
    (hu : QACorner.Point.place k u = F.prime w) :
    ∃ D : Marks k, Normalized F ht w D ∧ D.point (F.prime w) = u := by
  rcases u with ⟨q,ι⟩
  change finPlace (Arch.number k) ι = F.prime w at hu
  have hq : q = (F.prime w).resPrime :=
    (Subtype.ext (resPrime_finPlace (Arch.number k) ι)).symm.trans (congrArg FinPlace.resPrime hu)
  subst q
  obtain ⟨D,e,norm⟩ := choose_option F ht w ι hu
  exact ⟨D,norm,congrArg (Sigma.mk (F.prime w).resPrime) e⟩

abbrev Sample (j : Fin l) := F.Marked hn j (menu j)
def plain (j : Fin l) (z : Sample F hn menu j) := F.unmark hn j (menu j) z
local notation "V" => Sample F hn menu
local notation "u" => plain F hn menu

structure AtSample (j : Fin l) (z : Sample F hn menu j) where
  selection : Chosen z p
  D : Marks k
  norm : Normalized F ht (u j z) D
  eq : D.point (F.prime (u j z)) = QACorner.point selection.point

abbrev Pointers := ∀ j (z : Sample F hn menu j), AtSample F ht hn menu j z

theorem pointers_exist (sur : ∀ j, Function.Surjective (menu j).q) :
    Nonempty (Pointers F ht hn menu) := by
  suffices ∀ j (z : V j), Nonempty (AtSample F ht hn menu j z) from
    ⟨fun j z => Classical.choice (this j z)⟩
  intro j z
  obtain ⟨s⟩ := choose_once z (dvd_pow_self p (Nat.succ_ne_zero m)) (sur j)
  obtain ⟨D,norm,eq⟩ := lift_option F ht (u j z) (QACorner.point s.point) s.place
  exact ⟨⟨s,D,norm,eq⟩⟩

variable (C₀ : Pointers F ht hn menu)
def unmarkAll (z : ∀ j, V j) : F.Vertex := fun j => u j (z j)

def traceInertia (z : ∀ j, V j) (i : Fin l) :=
  (C₀ i (z i)).D.τ (F.prime (u i (z i)))

def unmarkGrid (Z : Sampling.Uniform.Grid (Sample F hn menu) M) : F.Matrix M :=
  fun j a => u j (Z j a)

theorem extend_marks (Z : Sampling.Uniform.Grid (Sample F hn menu) M)
    (apart : ∀ j, Function.Injective (F.prime ∘ unmarkGrid F hn menu Z j)) :
    ∃ E : ByOption F, NormalOptions F ht E ∧
      ∀ j a, E j (u j (Z j a)) = (C₀ j (Z j a)).D := by
  let Y := unmarkGrid F hn menu Z
  let good (j : Fin l) (y : F.OptionAt j) :=
    if h : ∃ a, Y j a = y then (C₀ j (Z j h.choose)).D
    else (choose_option F ht y (pointAt _) (finPlace_pointAt _)).choose
  refine ⟨good,?_,?_⟩
  · intro j y
    unfold good
    split
    · rename_i h
      exact (congrArg (fun a => Normalized F ht a (C₀ j (Z j h.choose)).D)
        h.choose_spec).mp (C₀ j (Z j h.choose)).norm
    exact (choose_option F ht y (pointAt _) (finPlace_pointAt _)).choose_spec.2
  intro j a
  have h : ∃ a', Y j a' = u j (Z j a) := ⟨a,rfl⟩
  unfold good
  rw [dite_eq_left h]
  have same : h.choose = a := apart j (congrArg F.prime h.choose_spec)
  rw [same]

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.lift_option
#print axioms MRField.ChangeLattice.pointers_exist
#print axioms MRField.ChangeLattice.extend_marks
