import MRField.Release.QAProbeDesign

/-! Simultaneous archive of the normalized old coefficients. Its
validity is independent of any uniform bound on the large menu. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200
namespace QAProbe.Native
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

open Panel
local notation "G₀" => GK (Arch.number k)

local instance : DistribMulAction (GK (Arch.number k)) (ZMod p) :=
  tateAction (Arch.number k) p

namespace Design
variable {D : Design F W} {cols : Fin 3 → F.Vertex}
namespace eligible
variable (ok : D.eligible cols)

def row (ok : D.eligible cols) (d : Boxes W) := (ok d).some

def archive (ok : D.eligible cols) : Archive W G₀ where
  coeff := D.joint cols
  τ := D.mark cols
  sheets a b := (ok.row (a,b)).box.twin.sheet (D.reading (cols 0)
    (alternative F W cols (a,b))) (ok.row (a,b)).box.equation
  old a b := by
    let R := ok.row (a,b)
    apply Twin.old
    · intro g I hi
      exact (R.box.model g I (hi.trans sdiff_subset)).trans (D.joint_cut cols g (a,b) I hi)
    · exact R.left
    · exact R.right
    intro a i e I hi
    exact (R.box.model _ _ hi).trans (R.ends a i e I hi)

def coordinates (ok : D.eligible cols) : ok.archive.Coordinates where
  scalar _ _ b := b
  left d := (ok.row d).box.twin.X.unique
  right d := (ok.row d).box.twin.Y.unique
  center _ _ _ he := he ∅ (empty_subset _)

theorem continuous : ok.archive.ContinuousSheets :=
  fun d => ⟨(ok.row d).box.lcX,(ok.row d).box.lcY,(ok.row d).box.lcB⟩

theorem quiet : ok.archive.Unramified (QAProbe.allowed F cols) := by
  intro q ρ out g hg d
  exact (ok.row d).box.outside q ρ
    (fun h => out (face_allowed F W cols d W.J _ (D.le_support _ _ h))) g hg

end eligible

variable (D)

def batch : Batch F W 3 where
  Aux := Unit
  ok v _ := D.eligible v
  data j := eligible.archive j.prop
  digits j := eligible.coordinates j.prop

def index (cols : Fin 3 → F.Vertex) (ok : D.eligible cols) : D.batch.Index :=
  ⟨(cols,()),ok⟩

theorem valid (j : D.batch.Index) : D.batch.Valid j := by
  have ok : D.eligible j.val.1 := j.prop
  let T := D.batch.data j
  have lc : T.ContinuousSheets := ok.continuous
  have hu : T.Unramified (QAProbe.allowed F j.val.1) := ok.quiet
  constructor
  · intro d H
    have hx := (lc d).1.comp (fun x => (T.sheet d).X x H.val)
    have hy := (lc d).2.1.comp (fun y => (T.sheet d).Y y H.val)
    exact hx.prodMk (hy.prodMk ((lc d).2.2.comp ((D.batch.digits j).scalar d H.val)))
  · exact D.inertia j.val.1
  intro q ρ hout g hg d H
  obtain ⟨hx,hy,hb⟩ := hu q ρ hout g hg d
  obtain ⟨hx',hy',hb'⟩ := hu q ρ hout 1 (Subgroup.one_mem _) d
  change ((T.sheet d).X ((T.sheet d).x g) H.val,(T.sheet d).Y ((T.sheet d).y g) H.val,
    (D.batch.digits j).scalar d H.val ((T.sheet d).b g)) =
    ((T.sheet d).X ((T.sheet d).x 1) H.val,(T.sheet d).Y ((T.sheet d).y 1) H.val,
    (D.batch.digits j).scalar d H.val ((T.sheet d).b 1))
  rw [hx,hy,hb,hx',hy',hb']

theorem observed (j : D.batch.Index) :
    (D.batch.data j).observed = D.span j.val.1 := rfl

theorem reads (j : D.batch.Index) (d : Boxes W) :
    (D.batch.data j).topAt d =
      D.reading (j.val.1 0) (alternative F W j.val.1 d) := rfl

theorem marked [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W]
    (hi : i ≠ 0) (j : D.batch.Index) :
    ∃ Q : (D.batch.data j).Carried F D.batch.catalogue (Archive.precision W) 3,
      Q.vertices = j.val.1 :=
  D.batch.marked (D.valid j) D.z hi

end Design
end QAProbe.Native
#print axioms QAProbe.Native.Design.eligible.archive
#print axioms QAProbe.Native.Design.eligible.coordinates
#print axioms QAProbe.Native.Design.eligible.continuous
#print axioms QAProbe.Native.Design.eligible.quiet
#print axioms QAProbe.Native.Design.batch
#print axioms QAProbe.Native.Design.valid
#print axioms QAProbe.Native.Design.observed
#print axioms QAProbe.Native.Design.reads
#print axioms QAProbe.Native.Design.marked
