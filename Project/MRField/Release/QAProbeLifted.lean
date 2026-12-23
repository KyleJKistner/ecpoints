import MRField.Release.QAProbePuncture
import MRField.Release.QAProbeUnused

/-! Lifting the two sides at once. All choices at the distinguished
direction give the same old readings. The new direction can be omitted
when constructing only the old scalar sheet. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6400
namespace QAProbe
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions MRChecks.Cochains MRChecks.Primitive
open Panel MRField.Orbit
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

local notation "G₀" => GK (Arch.number k)


namespace Panel
theorem alternative_out (v : Fin 3 → F.Vertex) (d : Boxes W) {j : Fin l} (out : j ∉ W.J) :
    alternative F W v d j = v 0 j := by
  have np : j ∉ W.s.pads := fun h => out ((mem_union.mp h).elim
    (fun e => W.s.il e) (fun e => W.s.ir e))
  have nc : j ∉ W.s.cells := fun h => out (mem_sdiff.mp h).1
  rw [alternative,dite_eq_right np,dite_eq_right nc]

theorem slope_agree {j i : Fin l} {ht : t ≤ m} {side : Bool} {u v w : F.Vertex}
    (g : G₀) (h : v i = w i) :
    slopeAt F j ht side u v g i = slopeAt F j ht side u w g i := by
  have eq : face F u v {i} = face F u w {i} :=
    face_congr (Finset.Subset.refl _) (fun a ha => (mem_singleton.mp ha).symm ▸ h)
  rw [slopeAt,slopeAt,ratio,ratio,eq]

end Panel

namespace LatticeMap.Proper
variable {V : Type} [AddCommGroup V] [Module (ZMod p) V] {L : LatticeMap A p t V}
    {j : Fin l} {B : Finset (Fin l)} {ht : t ≤ m} {sign : Bool} {shift : Trace A p t}
    {u v w : F.Vertex} (ok : L.Proper F j ht sign shift u v B)

theorem along (out : j ∉ B) (same : ∀ i ∈ B, v i = w i)
    (R : Digit p t (MRField.Geom A) V) (eq : R = L.digit) :
    (L.scale F j ht sign u v out (coefficients out ok)).Along F ht sign shift u w R where
  digit := eq
  action := L.base_apply F j ht sign u v
  switches g i hi := slope_agree g (same i hi)
  projected g I hi := by
    rw [old_agree F j ht sign shift u w v g I (fun i h => (same _ (hi h)).symm)]
    exact ok.projected out g I hi

end LatticeMap.Proper

namespace ReadingPlan
variable (P : ReadingPlan A m t W)

structure Lattices where
  left : LatticeMap A p t W.V
  right : LatticeMap A p t W.W
  first : P.red.left = left.digit
  second : P.red.right = right.digit

namespace Lattices
variable {P} (D : P.Lattices) (F) (v : Fin 3 → F.Vertex) (b : Boxes W)

structure Punctured (a : F.Vertex) : Prop where
  same : ∀ i ∈ W.J, a i = alternative F W v b i
  left : D.left.Proper F P.z P.ht P.red.sign (P.red.shift P.red.sign) (v 0) a W.J
  right : D.right.Proper F P.z P.ht (!P.red.sign) (P.red.shift (!P.red.sign)) (v 0) a W.J

structure Old : Prop where
  left : D.left.Cleared F P.z P.ht P.red.sign (P.red.shift P.red.sign)
    (v 0) (alternative F W v b) W.J
  right : D.right.Cleared F P.z P.ht (!P.red.sign) (P.red.shift (!P.red.sign))
    (v 0) (alternative F W v b) W.J

variable {D F v b} {a : F.Vertex}

theorem Old.punctured (H : D.Old F v b) : D.Punctured F v b (alternative F W v b) :=
  ⟨fun _ _ => rfl,H.left.proper (alternative_out v b P.z_out),
    H.right.proper (alternative_out v b P.z_out)⟩

def Punctured.scaled (H : D.Punctured F v b a) : P.Scaled F v b where
  T := Twin.ofSides (W := W)
    (D.left.side F P.z P.ht P.red.sign (v 0) a P.z_out
      (LatticeMap.Proper.coefficients P.z_out H.left))
    (D.right.side F P.z P.ht (!P.red.sign) (v 0) a P.z_out
      (LatticeMap.Proper.coefficients P.z_out H.right))
  L := D.left.scale F P.z P.ht P.red.sign (v 0) a P.z_out
    (LatticeMap.Proper.coefficients P.z_out H.left)
  R := D.right.scale F P.z P.ht (!P.red.sign) (v 0) a P.z_out
    (LatticeMap.Proper.coefficients P.z_out H.right)
  left := H.left.along P.z_out H.same _ D.first
  right := H.right.along P.z_out H.same _ D.second

def Old.scaled (H : D.Old F v b) : P.Scaled F v b := H.punctured.scaled

end Lattices
end ReadingPlan
end QAProbe

#print axioms QAProbe.Panel.alternative_out
#print axioms QAProbe.LatticeMap.Proper.along
#print axioms QAProbe.ReadingPlan.Lattices.Punctured.scaled
#print axioms QAProbe.ReadingPlan.Lattices.Old.scaled
