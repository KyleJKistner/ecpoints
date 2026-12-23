import MRField.Release.QAProbeRealize

/-! The old feasible list may use different supplied normalizations at a
site when the single-prime character changes. This witness is internal
to an unmarked triple. Neither the scalar reference nor the joint span
depends on the normalization witness. -/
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


def usingMarks (D : Marks k) : ReadingPlan A m t W := { P with marks := D }

variable [act : DistribMulAction (GK (Arch.number k)) (ZMod p)]

def admissible : Prop := ∃ D, (P.usingMarks D).Feasible F v

theorem admitted (ok : P.Feasible F v) : P.admissible F v := ⟨P.marks,ok⟩

variable {P F v}

theorem witness (ha : P.admissible F v) :
    (P.usingMarks ha.choose).Feasible F v := ha.choose_spec

variable (P F)

def portfolio : Batch F W 3 where
  Aux := Unit
  ok v _ := P.admissible F v
  data k := (witness k.prop).archive
  digits k := (witness k.prop).coordinates

def entry (v : Fin 3 → F.Vertex) (ha : P.admissible F v) : (P.portfolio F).Index :=
  ⟨(v,()),ha⟩

theorem valid_entry (hs : badPlaces A p ⊆ s.S) (idx : (P.portfolio F).Index) :
    (P.portfolio F).Valid idx := by
  have ok : P.admissible F idx.val.1 := idx.prop
  exact Batch.actual (P.portfolio F) idx hs P.z P.ht P.red ok.choose
    (witness ok).hasPairs rfl (witness ok).descended

theorem entry_span (idx : (P.portfolio F).Index) :
    ((P.portfolio F).data idx).observed = P.red.span F P.z P.ht idx.val.1 := rfl

theorem entry_value (idx : (P.portfolio F).Index) (d : Boxes W) :
    ((P.portfolio F).data idx).topAt d =
      P.reading F (idx.val.1 0) (alternative F W idx.val.1 d) := rfl

end ReadingPlan
end QAProbe
#print axioms QAProbe.ReadingPlan.admitted
#print axioms QAProbe.ReadingPlan.witness
#print axioms QAProbe.ReadingPlan.portfolio
#print axioms QAProbe.ReadingPlan.valid_entry
#print axioms QAProbe.ReadingPlan.entry_span
#print axioms QAProbe.ReadingPlan.entry_value
