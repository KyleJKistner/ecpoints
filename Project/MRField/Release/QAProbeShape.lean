import MRField.Release.QAProbePieceFit
import MRField.Release.QAProbeDesignBatch

/-! Paired normalized columns. The auxiliary coordinate may be
changed as soon as the old coefficients containing it are integral. -/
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

structure Shape (A : SAV.AbVar k) (m t : ℕ) (W : Plan p l Λ) where
  z : Fin l
  o : Fin l
  z_out : z ∉ W.J
  o_out : o ∉ W.J
  diff : z ≠ o
  ht : t ≤ m
  sign : Bool
  left : Working A p t W.V
  right : Working A p t W.W

namespace Shape
variable (S : Shape A m t W) (F : r.Panel e.event) (E : ByOption F)
    (u v : F.Vertex)

abbrev X := S.left.column F S.z S.ht S.sign
abbrev Y := S.right.column F S.z S.ht (!S.sign)

def design : Design F W where
  z := S.z
  o := S.o
  z_out := S.z_out
  o_out := S.o_out
  diff := S.diff
  marks := E
  val u v g I := ((S.X F).coeff u v g I,(S.Y F).coeff u v g I)
  agree u v w g I same :=
    Prod.ext ((S.X F).agree u v I w g same) ((S.Y F).agree u v I w g same)

local notation "D" => S.design F E

theorem sites_extra :
    (D).sites (face F u v {S.o}) v = (D).sites u v := by
  ext w
  refine or_congr Iff.rfl (or_congr ?_ Iff.rfl)
  constructor <;> rintro ⟨j,hj,ho,e⟩
  · exact ⟨j,hj,ho,by simpa [face,show j ≠ S.o from ho] using e⟩
  exact ⟨j,hj,ho,by simpa [face,show j ≠ S.o from ho] using e⟩

def Extra : Prop :=
  ∀ I ⊆ W.J, (S.X F).Fits u v (insert S.o I) ∧ (S.Y F).Fits u v (insert S.o I)

theorem extra (fit : S.Extra F u v) :
    (D).reading (face F u v {S.o}) v = (D).reading u v := by
  rw [Design.reading, Design.reading,S.sites_extra F E u v]
  apply primitive_eq
  intro g I hi
  have ho : S.o ∉ I := fun h => S.o_out (hi h)
  exact Prod.ext ((S.X F).extra u v I ho (fit I hi).1 g)
    ((S.Y F).extra u v I ho (fit I hi).2 g)

variable {M : ℕ} (Y₀ : F.Matrix M) (a₀ b₀ : Fin l → Fin M) (J' : Finset (Fin l))

structure Pair (n : ℕ) where
  x : S.left.Realization F S.z S.ht S.sign E Y₀ a₀ b₀ J' n
  y : S.right.Realization F S.z S.ht (!S.sign) E Y₀ a₀ b₀ J' n

theorem proper {I J : Finset (Fin l)} {j : Fin l} (out : j ∉ J) (hi : I ⊆ J) :
    I ⊂ insert j J :=
  ⟨hi.trans (subset_insert _ _),fun h => out (hi (h (mem_insert_self _ _)))⟩

theorem Pair.extra {n : ℕ} (B : S.Pair F E Y₀ a₀ b₀ (insert S.o W.J) n) :
    S.Extra F (F.corner Y₀ a₀) (F.corner Y₀ b₀) := by
  intro I hi
  have hp := proper (j := S.z) (J := insert S.o W.J)
    (by simp [S.diff,S.z_out]) (insert_subset_insert S.o hi)
  exact ⟨B.x.fit _ hp,B.y.fit _ hp⟩

end Shape
end QAProbe.Native
#print axioms QAProbe.Native.Shape.design
#print axioms QAProbe.Native.Shape.sites_extra
#print axioms QAProbe.Native.Shape.extra
#print axioms QAProbe.Native.Shape.proper
#print axioms QAProbe.Native.Shape.Pair.extra
