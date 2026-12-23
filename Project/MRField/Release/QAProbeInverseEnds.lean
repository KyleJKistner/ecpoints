import MRField.Release.QAInterpReadings
import MRField.Release.QAProbeInverted

/-! Vanishing on the stored marks follows from vanishing on the
recorded options and the inverse identity of the old cocycle. -/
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



variable (D : Design F W) (E : ByOption F) (cols : Fin 3 → F.Vertex)
    {M : ℕ} (Y : F.Matrix M) (u v : F.Vertex) (Q : D.BoxAt u v)
include Q in
theorem Design.inverse_ends (listed : ∀ b i, ∃ w, cols b i = Y i w)
    (norm : ∀ i, endsAt W.s.l i ∨ endsAt W.s.r i → ∀ b, ∀ H ⊆ W.J,
      D.val u v (Arch.group k (optionMark F E Y i b)) H = 0)
    (a : Rows W) (i : Fin l) (hi : endsAt W.s.l i ∨ endsAt W.s.r i)
    (H : Finset (Fin l)) (hh : H ⊆ W.J) :
    D.val u v ((D.withMarks (backwards E)).mark cols a i) H = 0 := by
  have hp := ends_pad W hi
  obtain ⟨b,hb⟩ : ∃ w, pickAt F cols (a ⟨i,hp⟩) i = Y i w := by
    unfold pickAt
    split <;> exact listed _ i
  rw [inverse_mark]
  apply Q.inverse _ H hh
  intro J hJ
  have he : (D.withMarks E).mark cols a i =
      Arch.group k ((E i (pickAt F cols (a ⟨i,hp⟩) i)).τ
        (F.prime (pickAt F cols (a ⟨i,hp⟩) i))) := by
    rw [Design.mark,dite_eq_left hp]
    rfl
  rw [he,hb]
  exact norm i hi b J hJ

end QAProbe.Native
#print axioms QAProbe.Native.Design.inverse_ends
