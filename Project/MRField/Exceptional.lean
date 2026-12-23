
import MRField.Definition
import MRField.Ranks

/-!
# Exact finite exceptions to passing from rank to points

There is one finite list depending only on A, k and the degree bound.
The fields on the list must be avoided even if ranks happen to agree.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MRField
open MRChecks.Points SAV Module

variable {k : Type} [Field k] [NumberField k] (A : AbVar k)

def Stable (L : Ext k) := Function.Surjective (A.map (IsScalarTower.toAlgHom k k L))

def Growth (L : Ext k) := finrank ℤ (A.Point k) < finrank ℤ (A.Point L)

def Bounded (k : Type) [Field k] (d : ℕ) :=
  {L : Ext k // FiniteDimensional k L ∧ IsGalois k L ∧ finrank k L ≤ d}

namespace Bounded
variable {d : ℕ}
abbrev field (i : Bounded k d) : Ext k := i.val
instance (i : Bounded k d) : FiniteDimensional k (field i) := i.property.1
instance (i : Bounded k d) : IsGalois k (field i) := i.property.2.1
omit [NumberField k] in
theorem size (i : Bounded k d) : finrank k (field i) ≤ d := i.property.2.2
end Bounded

theorem exceptions (d : ℕ) :
    ∃ bad : Finset (Ext k),
      (∀ B ∈ bad, B ≠ ⊥ ∧ FiniteDimensional k B) ∧
      ∀ L : Ext k, ∀ [FiniteDimensional k L] [IsGalois k L], finrank k L ≤ d →
        (¬ Stable A L ↔ Growth A L ∨ ∃ B ∈ bad, B ≤ L) := by
  classical
  let f := Bounded.field (k := k) (d := d)
  let size : ∀ i : Bounded k d, finrank k (f i) ≤ d := Bounded.size
  let D := geometric A f size
  obtain ⟨s, nonbase, cover⟩ := finite_list D
  refine ⟨s.image (fieldOf A), ?_, ?_⟩
  · intro B hB
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hB
    exact ⟨fun h => nonbase x hx ((fieldOf_bot A x).mp h),fieldOf_finite A x⟩
  intro L _ _ small
  let i : Bounded k d := ⟨L,inferInstance,inferInstance,small⟩
  have same : i ∈ equal D ↔ Stable A L := equal_iff A L
  have jump : i ∈ newRank D ↔ Growth A L := rank_event A f size i
  constructor
  · intro ne
    by_cases gain : Growth A L
    · exact .inl gain
    obtain ⟨x,hx,h⟩ := cover i (mt jump.mp gain) (mt same.mp ne)
    exact .inr ⟨fieldOf A x,Finset.mem_image_of_mem _ hx,(fieldOf_le A x L).mpr h⟩
  · intro h eq
    have toBase : ptsAt A L = basePoints A := (equal_iff A L).mpr eq
    rcases h with gain | ⟨B,hB,hsub⟩
    · obtain ⟨x,hx,hx'⟩ := jump.mpr gain
      exact hx' 1 one_pos (by rw [one_smul]; exact toBase.le hx)
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hB
    exact nonbase x hx (toBase.le ((fieldOf_le A x L).mp hsub))

end MRField
#print axioms MRField.exceptions
