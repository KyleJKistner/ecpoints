import MRField.RamifiedCondition
import MRField.ConditionBound

/-! # The truncated coboundaries are independent of the subspace -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
namespace MRField.Ambient
open MRField Orbit Isogeny
open scoped Classical

def valued {I V : Type} [AddCommGroup V] (B : AddSubgroup V) : AddSubgroup (I → V) where
  carrier := {x | ∀ i, x i ∈ B}
  zero_mem' := fun _ => B.zero_mem
  add_mem' hx hy := fun i => B.add_mem (hx i) (hy i)
  neg_mem' hx := fun i => B.neg_mem (hx i)


variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {ρ : DiscreteAction G M} {p a l : ℕ} [hp : Fact p.Prime]
    {φ : G →* Indices p a} {hc : IsLocallyConstant φ}
    (N : Kernel (twist (LastStep p a) ρ φ hc) (delta p a M) l)
    (H : N.Subspace) (U : Set G) {I : Subgroup G}

theorem cut_eq (good : InertiaGood ρ I p) (hr : ¬ I ≤ φ.ker) (hu : (I : Set G) ⊆ U)
    (r : N.Space →+ (U → N.Space)) (he : r = N.coboundary U) :
    (level N.parameter (Coeff.e p a + 1)).map r ⊓ valued H.H =
      N.condition H U (Coeff.e p a) := by
  subst r
  ext z
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hz⟩
    exact (N.condition_iff H good hr hu _).mpr ⟨hz,_,x,N.lift_killed hx,rfl⟩
  intro hz
  have ht := N.condition_le H U (Coeff.e p a) hz
  obtain ⟨x,hx,he⟩ := hz
  exact ⟨⟨x,N.lifts_le H U _ hx,he⟩,ht⟩

end MRField.Ambient
#print axioms MRField.Ambient.cut_eq
