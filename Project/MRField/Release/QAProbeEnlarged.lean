import MRField.Release.QAProbeLifted
import MRField.Release.QAProbeCup

/-! The enlarged old face at o supplies all cleared coefficients for
the old sheet and proves equality under reanchoring. A separate
punctured family with new option at z has the same old scalar equation. -/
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

open Inflation

namespace ReadingPlan.Lattices
variable {P : ReadingPlan A m t W} (D : P.Lattices)
    (F) (v : Fin 3 → F.Vertex) (b : Boxes W)

structure Enlarged (w : F.Vertex) : Prop where
  other : F.prime (w P.o) ≠ F.prime (v 0 P.o)
  same : ∀ i ∈ W.J, w i = alternative F W v b i
  left : D.left.Cleared F P.z P.ht P.red.sign (P.red.shift P.red.sign)
    (v 0) w (insert P.o W.J)
  right : D.right.Cleared F P.z P.ht (!P.red.sign) (P.red.shift (!P.red.sign))
    (v 0) w (insert P.o W.J)

variable {D F v b} {w a : F.Vertex}

theorem Enlarged.old (H : D.Enlarged F v b w) : D.Old F v b :=
  ⟨(H.left.restrict (subset_insert _ _)).change (fun i hi => (H.same i hi).symm),
    (H.right.restrict (subset_insert _ _)).change (fun i hi => (H.same i hi).symm)⟩

theorem Enlarged.extra (H : D.Enlarged F v b w) (Q : D.Punctured F v b a) :
    Q.scaled.Extra w where
  other := H.other
  agree := H.same
  left := ⟨H.left.trace,fun g I hi => H.left.mem g (insert P.o I)
    (insert_subset_insert P.o hi)⟩
  right := ⟨H.right.trace,fun g I hi => H.right.mem g (insert P.o I)
    (insert_subset_insert P.o hi)⟩

theorem Punctured.cup (Q : D.Punctured F v b a) :
    Q.scaled.T.oldCup = P.cupAt F (v 0) (alternative F W v b) :=
  (P.cup_eq _ _ _ _ Q.scaled.models).symm

variable [act : DistribMulAction (GK (Arch.number k)) (ZMod p)]

theorem Enlarged.reference (H : D.Enlarged F v b w) :
    P.reading F (face F (v 0) w {P.o}) w =
      P.reading F (v 0) (alternative F W v b) :=
  (H.extra H.old.punctured).reference

theorem Punctured.equation (Q : D.Punctured F v b a)
    (ok : P.solvable F (v 0) (alternative F W v b)) :
    ∀ g h, d1 (P.reading F (v 0) (alternative F W v b)) g h = Q.scaled.T.oldCup g h :=
  P.equation _ _ _ _ Q.scaled.models ok

theorem Enlarged.equation (H : D.Enlarged F v b w) (Q : D.Punctured F v b a)
    (ok : P.solvable F (v 0) (alternative F W v b)) :
    ∀ g h, d1 (P.reading F (face F (v 0) w {P.o}) w) g h = Q.scaled.T.oldCup g h := by
  rw [H.reference]
  exact Q.equation ok

end ReadingPlan.Lattices
end QAProbe

#print axioms QAProbe.ReadingPlan.Lattices.Enlarged.old
#print axioms QAProbe.ReadingPlan.Lattices.Enlarged.extra
#print axioms QAProbe.ReadingPlan.Lattices.Punctured.cup
#print axioms QAProbe.ReadingPlan.Lattices.Enlarged.reference
#print axioms QAProbe.ReadingPlan.Lattices.Punctured.equation
#print axioms QAProbe.ReadingPlan.Lattices.Enlarged.equation
