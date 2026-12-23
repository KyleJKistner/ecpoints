import MRField.Release.QAProbeWorkingTransport

/-! Clearing denominators before replacing a tag. The source points
need not themselves lie in the final lattice. The relative loss clears
each point and the order of the face supplies the remaining power. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 9000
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

local notation "π" => Coeff.pi p t
variable {V U R : Type} [AddCommGroup V] [AddCommGroup U]
    [Module (Coeff.O p t) V] [Module (Coeff.O p t) U] [AddCommGroup R]

namespace Column
variable (D : Column F V U R)

structure Clearing where
  depth : ℕ
  point : F.Vertex → SAV.GK k → U
  eq : ∀ w g, D.inc (point w g) = (Coeff.pi p t)^depth • D.val w g

namespace Clearing
variable {D} (Q : D.Clearing) (n : ℕ) (u v : F.Vertex) (I : Finset (Fin l))
    (g : GK (Arch.number k))

def denom : U →+ U :=
  (π^(Q.depth+(n+D.h)) • (LinearMap.id : U →ₗ[Coeff.O p t] U)).toAddMonoidHom

theorem regular : Function.Injective (Q.denom n) := by
  intro x y eq
  apply D.inj
  apply D.regular (Q.depth+(n+D.h))
  dsimp only
  rw [← map_smul,← map_smul]
  exact congrArg D.inc eq

def lifted : U :=
  if h : D.Fits u v I then (h ((Arch.group k).symm g)).choose else 0

theorem read (h : D.Fits u v I) : D.red (lifted (D := D) u v I g) = D.coeff u v g I := by
  rw [lifted,dite_eq_left h,coeff]
  exact (D.decode_eq #I (h _).choose_spec).symm

theorem point_eq (g : SAV.GK k) :
    D.inc (diff (fun S => Q.point (face F u v S) g) ∅ I) = π^Q.depth • D.raw u v I g := by
  simp only [raw,diff,map_sum,map_zsmul,Q.eq,Finset.sum_apply,Pi.smul_apply,Finset.smul_sum]
  exact sum_congr rfl (fun S _ => smul_comm _ _ _)

theorem arithmetic (h : D.Fits u v I) :
    Q.denom #I (lifted (D := D) u v I g) =
      diff (fun S => Q.point (face F u v S) ((Arch.group k).symm g)) ∅ I := by
  apply D.inj
  rw [Q.point_eq]
  change D.inc (π^(Q.depth+(#I+D.h)) • lifted (D := D) u v I g) = _
  rw [map_smul,pow_add π,mul_smul,lifted,dite_eq_left h]
  exact congrArg (fun y : V => π^Q.depth • y) (h _).choose_spec.symm

end Clearing
end Column

namespace Transport
variable {L : QAProbe.Native.Working A p t R} (B : Transport L)
    (F : r.Panel e.event) (j : Fin l) (ht : t ≤ m) (side : Bool)
local notation "D" => B.column F j ht side

def before (z : F.Vertex) (g : SAV.GK k) : B.start.space :=
  π • B.start.value m side (F.χ z) g -
    scalar p t (signed side (F.χ z) (layer_order F j ht z) g)⁻¹ • B.start.rep g B.shift +
    B.shift

private theorem linear_shift {A B C : Type} [CommRing C] [AddCommGroup A] [Module C A]
    [AddCommGroup B] [Module C B] (f : A →ₗ[C] B) (x c y : A) (y' : B)
    (a b : C) (h : f y = y') : f (a • x - b • y + c) = a • f x - b • y' + f c := by
  rw [map_add,map_sub,map_smul,map_smul,h]

theorem embedded (z : F.Vertex) (g : SAV.GK k) :
    B.embed (B.before F j ht side z g) = (D).val z g :=
  linear_shift B.embed (B.start.value m side (F.χ z) g) B.shift _ _ π
    (scalar p t (signed side (F.χ z) (layer_order F j ht z) g)⁻¹) (B.equiv g B.shift)

def clearing : (D).Clearing where
  depth := B.depth
  point z g := (B.inside_at (le_refl _) (B.before F j ht side z g)).choose
  eq z g := by
    rw [← B.embedded F j ht side z g]
    exact (B.inside_at (le_refl _) (B.before F j ht side z g)).choose_spec

end Transport
end QAProbe.Native
#print axioms QAProbe.Native.Column.Clearing.regular
#print axioms QAProbe.Native.Column.Clearing.read
#print axioms QAProbe.Native.Column.Clearing.point_eq
#print axioms QAProbe.Native.Column.Clearing.arithmetic
#print axioms QAProbe.Native.Transport.embedded
#print axioms QAProbe.Native.Transport.clearing
