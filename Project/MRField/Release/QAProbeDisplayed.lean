import MRField.Release.QAProbeEntry

/-! The actual punctured box is based at the displayed o-option.
The primitive that the finite menu reads is the one based at the other
o-option. They have exactly the same old coefficient functions. -/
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
variable {P : ReadingPlan A m t W} (D : P.Lattices) (F) (u a : F.Vertex)

structure BoxAt : Prop where
  left : D.left.Proper F P.z P.ht P.red.sign (P.red.shift P.red.sign) u a W.J
  right : D.right.Proper F P.z P.ht (!P.red.sign) (P.red.shift (!P.red.sign)) u a W.J

variable {D F u a}
namespace BoxAt
variable (Q : D.BoxAt F u a)

def twin : Twin G₀ (Coeff.pi p t) P.z W :=
  Twin.ofSides (W := W)
    (D.left.side F P.z P.ht P.red.sign u a P.z_out
      (LatticeMap.Proper.coefficients P.z_out Q.left))
    (D.right.side F P.z P.ht (!P.red.sign) u a P.z_out
      (LatticeMap.Proper.coefficients P.z_out Q.right))

theorem models : P.Models F u a Q.twin := by
  intro g I hi
  have hl := Q.left.along P.z_out (w := a) (fun _ _ => rfl) _ D.first
  have hr := Q.right.along P.z_out (w := a) (fun _ _ => rfl) _ D.second
  exact Prod.ext (hl.coeff g I hi) (hr.coeff g I hi)

end BoxAt

namespace Enlarged
variable {v : Fin 3 → F.Vertex} {b : Boxes W} {w : F.Vertex}
  (H : D.Enlarged F v b w)
  (Q : D.BoxAt F (face F (v 0) w {P.o}) a) (ha : ∀ i ∈ W.J, a i = w i)

include H ha in
theorem models : P.Models F (v 0) (alternative F W v b) Q.twin := by
  intro g I hi
  refine (Q.models g I hi).trans ?_
  refine Eq.trans ?_ ((H.extra H.old.punctured).pair g I hi)
  exact P.red.pair_agree F _ _ _ _ _ _ _ fun i h => ha i (hi h)

include H ha in
theorem displayed_cup : Q.twin.oldCup = P.cupAt F (v 0) (alternative F W v b) :=
  (P.cup_eq _ _ _ Q.twin (H.models Q ha)).symm

variable [act : DistribMulAction (GK (Arch.number k)) (ZMod p)]

include H ha in
theorem displayed_equation (adm : P.admissible F v) :
    ∀ g h, d1 (P.reading F (v 0) (alternative F W v b)) g h = Q.twin.oldCup g h :=
  P.equation _ _ _ Q.twin (H.models Q ha) ((witness adm).primitive b)

include H ha in
theorem menu_equation (adm : P.admissible F v) :
    ∀ g h, d1 (((P.portfolio F).data (P.entry F v adm)).topAt b) g h =
      Q.twin.oldCup g h := H.displayed_equation Q ha adm

include H ha in
theorem menu_fields (adm : P.admissible F v) :
    Inflated (P.sites F (v 0) (alternative F W v b))
        (((P.portfolio F).data (P.entry F v adm)).topAt b) ∧
    (∀ g h, d1 (((P.portfolio F).data (P.entry F v adm)).topAt b) g h =
      Q.twin.oldCup g h) :=
  ⟨(P.solved F _ _ ((witness adm).primitive b)).1,H.menu_equation Q ha adm⟩

end Enlarged
end ReadingPlan.Lattices
end QAProbe

#print axioms QAProbe.ReadingPlan.Lattices.BoxAt.twin
#print axioms QAProbe.ReadingPlan.Lattices.BoxAt.models
#print axioms QAProbe.ReadingPlan.Lattices.Enlarged.models
#print axioms QAProbe.ReadingPlan.Lattices.Enlarged.displayed_cup
#print axioms QAProbe.ReadingPlan.Lattices.Enlarged.displayed_equation
#print axioms QAProbe.ReadingPlan.Lattices.Enlarged.menu_fields
