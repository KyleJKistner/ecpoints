import MRField.Release.QAProbeNativeMenu

/-! A table depends on the unmarked options. The inertia witnesses
for its old archive can be chosen after a successful marked draw,
since both the coefficient span and all scalar readings are wholly
independent of those witnesses. The finite catalogue itself is
defined on the original triples, before the draw. -/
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
variable (D : Design F W) (cols : Fin 3 → F.Vertex)

def withMarks (E : ByOption F) : Design F W := {D with marks := E}

def possible := ∃ E : ByOption F, (D.withMarks E).eligible cols

variable {D cols}

def possible.archive (h : D.possible cols) : Archive W G₀ :=
  eligible.archive h.choose_spec

def possible.coordinates (h : D.possible cols) : h.archive.Coordinates :=
  eligible.coordinates h.choose_spec

variable (D)
def flexible : Batch F W 3 where
  Aux := Unit
  ok v _ := D.possible v
  data j := possible.archive j.prop
  digits j := possible.coordinates j.prop

def number (cols : Fin 3 → F.Vertex) (yes : D.possible cols) : D.flexible.Index :=
  ⟨(cols,()),yes⟩

theorem valid_flexible (j : D.flexible.Index) : D.flexible.Valid j := by
  have ok : D.possible j.val.1 := j.prop
  let D' := D.withMarks ok.choose
  have hv := D'.valid (D'.index j.val.1 ok.choose_spec)
  exact ⟨hv.lc,hv.inertia,hv.quiet⟩

theorem span_flexible (j : D.flexible.Index) :
    (D.flexible.data j).observed = D.span j.val.1 := rfl

theorem reading_flexible (j : D.flexible.Index) (d : Boxes W) :
    (D.flexible.data j).topAt d =
      D.reading (j.val.1 0) (alternative F W j.val.1 d) := rfl

variable [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W]
def choices : Catalogue K :=
  Catalogue.combine (fun a : Bool => if a then D.singles else D.flexible.catalogue)

theorem offers_old : D.choices.Includes D.flexible.catalogue :=
  Catalogue.includes (fun a : Bool => if a then D.singles else D.flexible.catalogue) false

theorem offers_single : D.choices.Includes D.singles :=
  Catalogue.includes (fun a : Bool => if a then D.singles else D.flexible.catalogue) true

end Design
end QAProbe.Native
#print axioms QAProbe.Native.Design.flexible
#print axioms QAProbe.Native.Design.valid_flexible
#print axioms QAProbe.Native.Design.span_flexible
#print axioms QAProbe.Native.Design.reading_flexible
#print axioms QAProbe.Native.Design.offers_old
#print axioms QAProbe.Native.Design.offers_single
