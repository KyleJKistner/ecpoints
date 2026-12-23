import MRField.FibreMovement
import MRField.JointPhase

/-!
# Indexing the two strings and the other cells by a single subset
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField.Phase
open MRChecks MRChecks.Fresh MRChecks.Directions MRChecks.Layout
open MRChecks.Translation MRChecks.Inertia MRChecks.Cochains
open scoped Classical BigOperators
variable {p k : ℕ} [Fact p.Prime] {Λ : Type}
    {G H D₀ C : Type} [Group G] [Group H] [Group D₀] [CommGroup C]
    {P : Plan p k Λ}
variable {ι : H →* G} {π : H →* D₀} {κ : D₀ →* C} {r : C} {t : Scored.Table k Λ}

def bits (S H : Finset (Fin k)) : Cell S Bool := fun i => decide (i.val ∈ H)

theorem different (P : Plan p k Λ) {H : Finset (Fin k)} (h : H ∈ P.J.powerset)
    (hn : H ≠ ∅) :
    (bits P.s.pads H,bits P.s.cells H) ≠ (bits P.s.pads ∅,bits P.s.cells ∅) := by
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  intro eq
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
  by_cases hp : i ∈ P.s.pads
  · have := congrFun e₁ ⟨i,hp⟩
    simp [bits,hi] at this
  have hc : i ∈ P.s.cells := Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp h hi,hp⟩
  have := congrFun e₂ ⟨i,hc⟩
  simp [bits,hi] at this

namespace OldReadings
variable (T : OldReadings P ι π κ r)

def corners (d : Slice κ r) (H : Finset (Fin k)) :=
  T.read d (bits P.s.pads H) (bits P.s.cells H)

theorem shifts (onto : Function.Surjective π)
    (joint : Joint.isolates (U P t) T.span) (det : wins P t) :
    Shifts P.J T.corners :=
  shifts_of_full T.read (T.full onto joint det)
    (bits P.s.pads ∅) (bits P.s.cells ∅) (fun _ => rfl)
    (fun _ h hn => ⟨_,_,different P h hn,fun _ => rfl⟩)

end OldReadings
end MRField.Phase
#print axioms MRField.Phase.OldReadings.shifts
