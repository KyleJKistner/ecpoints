import MRField.MixedAction
import MRField.ProfileOptimum

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 380000
namespace MRField.Isogeny
open Orbit
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {ρ : DiscreteAction G M} {p a l : ℕ} [hp : Fact p.Prime]

theorem one_lc (G : Type) [Group G] [TopologicalSpace G] (p a : ℕ) :
    IsLocallyConstant (1 : G →* Indices p a) := .const 1

def moveBlock (N : Family ρ p a l) (φ ψ : G →* Indices p a)
    (hc : IsLocallyConstant φ) (ht : IsLocallyConstant ψ)
    (H : (specialize N φ hc).Subspace) : (specialize N ψ ht).Subspace where
  H := H.H
  killed := H.killed
  stable g := by
    intro x hx
    change (specialize N ψ ht).action.act g x ∈ H.H
    exact (congrArg (· ∈ H.H) (specialize_same N φ ψ hc ht (H.killed hx) g)).mpr (H.stable g hx)

end MRField.Isogeny
