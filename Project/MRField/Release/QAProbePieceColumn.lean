import MRField.Release.QAProbeColumn
import MRField.Release.QAInterpPieceTable
import MRField.Release.QAInterpComponents
import MRField.Release.QAInterpRelattice

/-! A normalized column on the actual vertices of a panel.
The coefficient may be read in a different commensurable lattice. -/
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

open MRChecks.Power MRChecks.Raw
open MRField.Orbit MRScout.Tower
attribute [local instance 5000] pieceAdd pieceModule

structure Working (A : SAV.AbVar k) (p t : ℕ) [Fact p.Prime] (R : Type) [AddCommGroup R] where
  P : QADuality.Piece A p t
  shift : P.lattice
  h : ℕ
  U : Type
  [add : AddCommGroup U]
  [modU : Module (Coeff.O p t) U]
  inc : U →ₗ[Coeff.O p t] P.lattice
  inj : Function.Injective inc
  ρ : SAV.GK k →* Module.End (Coeff.O p t) U
  stable : ∀ g y, inc (ρ g y) = P.representation g (inc y)
  depth : ℕ
  inside : ∀ z : P.lattice, (Coeff.pi p t)^depth • z ∈ LinearMap.range inc
  M : Type
  [addM : AddCommGroup M]
  δ : AddMonoid.End M
  q : QACorner.Readings (Coeff.pi p t) U δ
  ξ : level δ 1 ≃+ R

attribute [instance] Working.add Working.modU Working.addM

namespace Working
variable {R : Type} [AddCommGroup R]
    (L : Working A p t R) (F : r.Panel e.event) (j : Fin l) (ht : t ≤ m) (side : Bool)
local notation "π" => Coeff.pi p t

def standard (P : QADuality.Piece A p t) (c₀ : P.lattice)
    (ξ : level P.proj.operator 1 ≃+ R) : Working A p t R where
  P := P
  shift := c₀
  h := 0
  U := P.lattice
  inc := LinearMap.id
  inj := Function.injective_id
  ρ := P.representation
  stable _ _ := rfl
  depth := 0
  inside _ := ⟨_,rfl⟩
  M := _
  δ := P.proj.operator
  q := componentReadings P
  ξ := ξ

def column : Column F L.P.lattice L.U R where
  val z g := π • L.P.value m side (F.χ z) g -
    scalar p t (signed side (F.χ z) (layer_order F j ht z) g)⁻¹ • L.P.representation g L.shift +
    L.shift
  h := L.h
  inc := L.inc
  inj := L.inj
  regular := L.P.regular
  red := L.ξ.toAddMonoidHom.comp (L.q.cut 1)
  kill x := by
    have e : L.q.cut 1 (π • x) = 0 := by
      apply Subtype.ext
      exact (L.q.step 1 x).trans ((L.q.down 0 x).trans (L.q.zero x))
    rw [AddMonoidHom.comp_apply,e,map_zero]

variable {M : ℕ} (Y : F.Matrix M) (u v : Fin l → Fin M)
local notation "G" => matrixGrid F j ht Y

theorem grid_raw (I : Finset (Fin l)) :
    (L.column F j ht side).raw (F.corner Y u) (F.corner Y v) I =
      diff (shifted G u v (actSign p t side) L.P.representation
        (L.P.values side G u v) L.shift) ∅ I := by
  unfold Column.raw
  apply congrArg (fun f => diff f ∅ I)
  funext S g
  rw [grid_face]
  rfl

end Working
end QAProbe.Native
#print axioms QAProbe.Native.Working.standard
#print axioms QAProbe.Native.Working.column
#print axioms QAProbe.Native.Working.grid_raw
