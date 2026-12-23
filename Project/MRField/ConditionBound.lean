import MRField.LocalWeight
import MRField.FirstQuotient

/-! # A uniform bound on all residual local conditions -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace MRField.Isogeny.Kernel
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
  {ρ : DiscreteAction G M} {D : AddMonoid.End M} {l : ℕ}
  (N : Kernel ρ D l) (H : N.Subspace) (U : Set G) (b : ℕ)

theorem lifts_le : N.lifts H U b ≤ level N.parameter (b+1) := by
  intro x hx
  rw [level.mem,pow_succ' N.parameter b,end_mul]
  exact H.killed ((N.lifts_iff H U _).mp hx).2

theorem condition_le {z : U → N.Space} (hz : z ∈ N.condition H U b) :
    ∀ g, z g ∈ H.H := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact fun g => ((N.lifts_iff H U x).mp hx).1 _ g.prop

variable [Finite D.ker] (hs : Function.Surjective D)
include hs

theorem bounded_lifts : Finite (N.lifts H U b) := by
  have := N.finite_parameter hs
  have := LiftGap.finite_levels N.parameter (b+1)
  exact Finite.of_injective (Set.inclusion (N.lifts_le H U b)) (Set.inclusion_injective _)

theorem bounded_condition : Finite (N.condition H U b) := by
  have := N.bounded_lifts H U b hs
  exact Set.finite_range (fun x : N.lifts H U b => N.coboundary U x.val) |>.subset
    (show (N.condition H U b : Set _) ⊆ _ from by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩) |>.to_subtype

theorem local_bound :
    Nat.card (N.condition H U b) ≤ Nat.card D.ker ^ (b+1) := by
  have := N.bounded_lifts H U b hs
  have := N.finite_parameter hs
  have := LiftGap.finite_levels N.parameter (b+1)
  have sub := AddSubgroup.card_le_of_le (N.lifts_le H U b)
  have f := card_image (N.lifts H U b) (N.coboundary U)
  rw [levels_card N hs (LiftGap.finite_levels D l),level.size D _ hs] at sub
  exact (Nat.le_of_dvd Nat.card_pos (show Nat.card (N.condition H U b) ∣ Nat.card (N.lifts H U b) from ⟨_,f.symm.trans (mul_comm _ _)⟩)).trans sub

end MRField.Isogeny.Kernel
#print axioms MRField.Isogeny.Kernel.local_bound
