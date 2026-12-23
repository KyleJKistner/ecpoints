import MRField.Release.QAProbePrecision
import MRField.Release.QAProbeDisplays

/-! A catalogue fixed on the unmarked space, with secondary readings centered
after the anchor is marked. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace QAProbe
open MRField MRField.Sampling MRField.Sampling.Experiment.Axes.Panel
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Sites MRField.Euler
open MRField.Primes.Cells MRField.Symbols Local Finset IntermediateField
open MRChecks.Layout MRChecks.Cochains
open scoped Classical

variable {k : Type} [Field k] [NumberField k]
  {L K : IntermediateField ℚ ℂ} [NumberField L] [NumberField K] {h : Arch.number k ≤ L}
  {n p : ℕ} [Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {a b U ε : ℝ} {x i J l t B : ℕ} {E : Character k → Prop}
  {e : Experiment s c E x U a b i J ε} {r : e.Axes l}
  {P : e.Vector → Prop} {F : r.Panel P}
  {Λ : Type} {W : Plan p l Λ}

open MRField.Phase MRChecks.Fresh Catalogue
namespace Archive

variable {G : Type} [Group G] (T : Archive W G)

/-- Unshifted top coefficient, independent of the old Frobenius choice. -/
def topAt (d : Boxes W) (g : G) : ZMod p := (T.sheet d).proj ((T.sheet d).b g)

def atAnchor (g : G) : Archive W G where
  coeff := T.coeff
  τ := T.τ
  sheets a c := { T.sheets a c with offset := T.topAt (a,c) g }
  old a c := by
    obtain ⟨co,lx,ly,fix,nx,ny⟩ := T.old a c
    exact ⟨co,lx,ly,fix,nx,ny⟩

theorem centered (d : Boxes W) (g y : G) :
    MRChecks.Fresh.value ((T.atAnchor g).sheet d) y = T.topAt d y - T.topAt d g := rfl

variable {C : Catalogue L} {T₀ : Archive W (GK (Arch.number k))}

theorem recenter (hr : T₀.ReadyAt F C B t) (g : GK (Arch.number k)) :
    (T₀.atAnchor g).ReadyAt F C B t := by
  refine ⟨hr.bounded,?_,hr.continuous,hr.inertia,hr.old_places⟩
  exact hr.listed

theorem anchored (A₀ : T₀.Carried F C B t) (hn : 1 < n) (z : Fin l)
    (base y : F.Marked hn z (marks F C)) (H : Finset (Fin l)) :
    let d := (bits W.s.pads H,bits W.s.cells H)
    (T₀.atAnchor (incl h (point F C base))).evaluateAt F y H =
      A₀.raw d (A₀.Q.read y).val - A₀.raw d (A₀.Q.read base).val := by
  intro d
  have he (w : F.Marked hn z (marks F C)) :
      A₀.raw d (A₀.Q.read w).val = T₀.topAt d (incl h (point F C w)) :=
    (congrArg (A₀.raw d) (read_point F C A₀.Q w).symm).trans (A₀.desc d _)
  rw [he,he]
  rfl

end Archive

/-- A finite auxiliary type and eligibility predicate may vary with the
stage. Old data and uniqueness of the square-free coefficients precede
the choice of any common marks. -/
structure Batch (F : r.Panel P) (W : Plan p l Λ) (t : ℕ) where
  Aux : Type
  [finite : Finite Aux]
  ok : (Fin t → F.Vertex) → Aux → Prop
  data : OldGrid F t Aux ok → Archive W (GK (Arch.number k))
  digits : ∀ j, (data j).Coordinates

attribute [instance] Batch.finite
namespace Batch
variable [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W]
  (b₀ : Batch F W t)

abbrev Index := OldGrid F t b₀.Aux b₀.ok

def catalogue : Catalogue L :=
  oldMenu F b₀.data (fun j => (b₀.digits j).bounded)

/-- The local tests are only needed on a history that will actually be used. -/
structure Valid (j : b₀.Index) : Prop where
  lc : ∀ d H, IsLocallyConstant (fun g => (b₀.digits j).digits d g H)
  inertia : ∀ a i, optionInertia F ((b₀.data j).τ a i)
  quiet : ∀ (q : Nat.Primes) (ρ : qbar →+* Qpbar q),
    ¬ QAProbe.allowed F j.val.1 (finPlace (Arch.number k) ρ) →
    ∀ g ∈ inertiaAt (Arch.number k) ρ, ∀ d H,
      (b₀.digits j).digits d g H = (b₀.digits j).digits d 1 H

theorem ready {j : b₀.Index} (hv : b₀.Valid j) :
    (b₀.data j).ReadyAt F b₀.catalogue (Archive.precision W) t :=
  Catalogue.ready F b₀.data (fun j => (b₀.digits j).bounded) j
    ((b₀.digits j).continuous hv.lc) hv.inertia ((b₀.digits j).unramified hv.quiet)

theorem marked {j : b₀.Index} (hv : b₀.Valid j) (z : Fin l) (hi : i ≠ 0) :
    ∃ M : (b₀.data j).Carried F b₀.catalogue (Archive.precision W) t, M.vertices = j.val.1 :=
  (b₀.data j).carry_using F z hi (b₀.ready hv) _ ((b₀.digits j).unramified hv.quiet)

end Batch
end QAProbe
#print axioms QAProbe.Archive.recenter
#print axioms QAProbe.Archive.anchored
#print axioms QAProbe.Batch.marked
