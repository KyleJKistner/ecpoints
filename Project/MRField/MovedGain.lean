import MRField.GraphCut
import MRField.LocalWeight

/-! # Equality of the scores after matching the local rotation -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 370000
namespace MRField.Ambient
open MRField Orbit Isogeny
open scoped Classical


variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {ρ : DiscreteAction G M} {p a l : ℕ} [hp : Fact p.Prime]
    {φ : G →* Indices p a} (hc : IsLocallyConstant φ)
    (N : Family ρ p a l)
    (H : (specialize N 1 (one_lc _ _ _)).Subspace) (U : Set G) {I : Subgroup G}


theorem moved_gain (θ : G → Indices p a) (he : ∀ t ∈ U, θ t = φ t)
    (good : InertiaGood ρ I p) (hr : ¬ I ≤ φ.ker) (hu : (I : Set G) ⊆ U) :
    Kernel.weight p (Nat.card (boundaryCut N H U θ)) - Kernel.weight p (Nat.card H.H) =
    (specialize N φ hc).defect (moveBlock N 1 φ (one_lc _ _ _) hc H) U p (Coeff.e p a) := by
  have h' : H.H = (moveBlock N 1 φ (one_lc _ _ _) hc H).H := rfl
  have e := boundary_eq hc N H U θ he good hr hu
  exact congrArg₂ (fun a b : ℤ => a - b)
    (congrArg (fun D : AddSubgroup (U → N.Space) => Kernel.weight p (Nat.card D)) e)
    (congrArg (fun D : AddSubgroup N.Space => Kernel.weight p (Nat.card D)) h')

end MRField.Ambient
#print axioms MRField.Ambient.moved_gain
