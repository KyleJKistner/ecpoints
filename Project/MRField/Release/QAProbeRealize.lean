import MRField.Release.QAProbeReference

/-! Building the unmarked batch. All auxiliaries are chosen before the
new prime is observed. The joint span and each old scalar reading are
independent of the proofs or the expansion boxes used to certify them. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6400
namespace QAProbe
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions MRChecks.Cochains MRChecks.Primitive
open Inflation Panel Catalogue
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

local notation "G₀" => GK (Arch.number k)

namespace ReadingPlan
variable (P : ReadingPlan A m t W) (F) (v : Fin 3 → F.Vertex)

abbrev mark := marksAt F W v P.marks

/-- Integral data for a sheet, before choosing the scalar primitive. -/
structure Realization (d : Boxes W) where
  T : Twin G₀ (Coeff.pi p t) P.z W
  coeff : P.Models F (v 0) (alternative F W v d) T
  left : ∀ u, T.X.Switches (P.mark F v u) (W.s.matchAt u d.1)
  right : ∀ u, T.Y.Switches (P.mark F v u) (-W.s.matchAt u d.1)

def EndZero : Prop := ∀ (d : Boxes W) u i, endsAt W.s.l i ∨ endsAt W.s.r i →
  ∀ H ⊆ W.J, P.pair F (v 0) (alternative F W v d) (P.mark F v u i) H = 0

variable [act : DistribMulAction (GK (Arch.number k)) (ZMod p)]

structure Feasible : Prop where
  boxes : ∀ d, Nonempty (P.Realization F v d)
  ends : P.EndZero F v
  primitive : ∀ d, P.solvable F (v 0) (alternative F W v d)

variable {P F v}
namespace Feasible
variable (ok : P.Feasible F v)

def model (ok : P.Feasible F v) (d : Boxes W) : P.Realization F v d := (ok.boxes d).some

def archive (ok : P.Feasible F v) : Archive W G₀ where
  coeff := P.red.joint F P.z P.ht v
  τ := P.mark F v
  sheets a c :=
    (ok.model (a,c)).T.sheet (P.reading F (v 0) (alternative F W v (a,c)))
      (P.equation F _ _ _ (ok.model (a,c)).coeff (ok.primitive (a,c)))
  old a c := by
    let E := ok.model (a,c)
    apply Twin.old
    · intro g I hi
      exact (E.coeff g I (hi.trans
        sdiff_subset)).trans (P.red.joint_cut F P.z P.ht v g (a,c) I hi)
    · exact E.left
    · exact E.right
    intro u i he H hH
    exact (E.coeff _ _ hH).trans (ok.ends _ u i he H hH)

def coordinates (ok : P.Feasible F v) : ok.archive.Coordinates where
  scalar _ _ b := b
  left d := (ok.model d).T.X.unique
  right d := (ok.model d).T.Y.unique
  center _ _ _ he := he ∅ (empty_subset _)

theorem hasPairs (ok : P.Feasible F v) : ok.archive.HasPairs F P.z P.ht P.red v :=
  fun d => (ok.model d).coeff

theorem descended (ok : P.Feasible F v) (d : Boxes W) :
    Inflated (QAProbe.allowed F v) (ok.archive.sheet d).b :=
  (P.solved F _ _ (ok.primitive d)).1.mono fun w hw =>
    face_allowed F W v d W.J w (P.sites_le F _ _ w hw)

end Feasible

variable (P F)

def batch : Batch F W 3 where
  Aux := Unit
  ok v _ := P.Feasible F v
  data k := Feasible.archive k.prop
  digits k := Feasible.coordinates k.prop

theorem valid (hs : badPlaces A p ⊆ s.S) (idx : (P.batch F).Index) :
    (P.batch F).Valid idx :=
  Batch.actual (P.batch F) idx hs P.z P.ht P.red P.marks
    (Feasible.hasPairs idx.prop) rfl (Feasible.descended idx.prop)

def index (v : Fin 3 → F.Vertex) (ok : P.Feasible F v) : (P.batch F).Index :=
  ⟨(v,()),ok⟩

theorem observed (idx : (P.batch F).Index) :
    ((P.batch F).data idx).observed = P.red.span F P.z P.ht idx.val.1 := rfl

theorem evaluates (idx : (P.batch F).Index) (d : Boxes W) :
    ((P.batch F).data idx).topAt d =
      P.reading F (idx.val.1 0) (alternative F W idx.val.1 d) := rfl

theorem marked (hs : badPlaces A p ⊆ s.S) [Module.Finite (ZMod p) W.V]
    [Module.Finite (ZMod p) W.W] (hi : i ≠ 0) (idx : (P.batch F).Index) :
    ∃ Q : ((P.batch F).data idx).Carried F (P.batch F).catalogue (Archive.precision W) 3,
      Q.vertices = idx.val.1 :=
  (P.batch F).marked (P.valid F hs idx) P.z hi

end ReadingPlan
end QAProbe
#print axioms QAProbe.ReadingPlan.Feasible.archive
#print axioms QAProbe.ReadingPlan.Feasible.coordinates
#print axioms QAProbe.ReadingPlan.Feasible.hasPairs
#print axioms QAProbe.ReadingPlan.Feasible.descended
#print axioms QAProbe.ReadingPlan.batch
#print axioms QAProbe.ReadingPlan.valid
#print axioms QAProbe.ReadingPlan.observed
#print axioms QAProbe.ReadingPlan.evaluates
#print axioms QAProbe.ReadingPlan.marked
