import MRField.Release.QAInterpWorkingLabels
import MRField.Release.QAInterpChoices

/-! Only the current character and one mark in each chosen option
enter this record. All auxiliary choices of a reference give equal lists. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8600
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Interpolation MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] {p m t l M n d : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (ref : F.Vertex) (j' : Fin l) (ref' : F.Vertex)
  {P : QADuality.Piece A p t} (L : Working P) (side : Bool)

namespace Working

theorem common_eq :
    L.commonTests F j ht ref side = L.commonTests F j' ht ref' side := by
  have h : conditions A (fixedRegion F) (fixedTwist F j ht ref side) =
      conditions A (fixedRegion F) (fixedTwist F j' ht ref' side) :=
    le_antisymm (conditions_on _ (fixed_everywhere F j ht ref' side ref))
      (conditions_on _ (fixed_everywhere F j' ht ref side ref'))
  unfold commonTests tests QADuality.Piece.localTests
  rw [h]

theorem list_eq (d : ℕ) : L.list F j ht ref side d = L.list F j' ht ref' side d := by
  unfold list
  rw [L.common_eq F j ht ref j' ref' side]

end Working
namespace WorkingPair
variable (B : WorkingPair A p t) (n d : ℕ)
    (χ : Character k) (θ : Fin l → SAV.GK k)

def stamp : Paired A p t n l (l+d) := fun b =>
  let L := B.lat b
  let x := L.value m b χ
  (fun i => L.encode n (Submodule.Quotient.mk (x (θ i))),
   fun i => L.encode n (Submodule.Quotient.mk (x (L.list F j ht ref b d i))))

theorem stamp_eq :
    B.stamp F j ht ref n d χ θ = B.stamp F j' ht ref' n d χ θ := by
  funext b
  simp only [stamp,Working.list_eq F j ht ref j' ref']

variable (E E' : ByOption F) (z : F.Vertex)

theorem paint_stamp : B.paint F j ht ref E n d z =
    B.stamp F j ht ref n d (F.χ z) (fun i => (E i (z i)).τ (F.prime (z i))) := rfl

theorem paint_eq (h : ∀ i, (E i (z i)).τ (F.prime (z i)) = (E' i (z i)).τ (F.prime (z i))) :
    B.paint F j ht ref E n d z = B.paint F j' ht ref' E' n d z := by
  rw [B.paint_stamp,B.paint_stamp,B.stamp_eq F j ht ref j' ref',funext h]

variable {I : Type} (family₀ : I → WorkingPair A p t) (extra : I → Character k → Prop)

def stampColor : Option I × Paired A p t n l (l+d) :=
  let q := label family₀ extra m d χ
  (q, match q with
    | some i => (family₀ i).stamp F j ht ref n d χ θ
    | none => 0)

theorem stamp_record
    (h : ∀ i, θ i = (E i (z i)).τ (F.prime (z i))) :
    stampColor F j ht ref n d (F.χ z) θ family₀ extra =
      recordColor F j' ht ref' E family₀ extra n d z := by
  rw [funext h]
  cases hq : label family₀ extra m d (F.χ z) <;>
    simp only [stampColor,recordColor,hq,paint_stamp,stamp_eq F j ht ref j' ref']

end WorkingPair
end QAInterp
#print axioms QAInterp.Working.common_eq
#print axioms QAInterp.Working.list_eq
#print axioms QAInterp.WorkingPair.stamp_eq
#print axioms QAInterp.WorkingPair.paint_stamp
#print axioms QAInterp.WorkingPair.paint_eq
#print axioms QAInterp.WorkingPair.stamp_record
