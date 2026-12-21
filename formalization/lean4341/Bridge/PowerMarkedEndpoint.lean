import Bridge.PowerMarkedSite
import Bridge.PowerMarkedImages

/-!
# The coprime branch from a first-interval endpoint estimate

The subgroup and its full inertia order are fixed independently of
the tolerance. The remaining prime estimates concern the unnormalised
arithmetic endpoints and the split tests in a covered cell.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000

namespace ECPoints.Conductor.Primitive
open ECPoints.Statement ECPoints.Resample ECPoints.Global.RelativeVariety
open ECPoints.PowerLocal.Replacement ECPoints.PowerLocal
open ECPoints.Exclusion ECPoints.Global.NorthBridge
open Selmer.Support Filter HaarFinite
open scoped Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G] (hG : IsPGroup p.val G)
  (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (X : ℝ)
  {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℝ → ℕ)

open ECPoints.PowerLocal.Conditioning

open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
variable (S : PrimeSet) (hb : ∀ q, MarkedData.bad E p q → q ∈ ({p} ∪ S : PrimeSet))
    (C : Subgroup G) (n : ℕ)

/-- Conditions for just one fixed full-projection inertia subgroup. -/
def AtPivot : Prop :=
  ∃ (M : ℕ) (δ c K d : ℝ), 0 < δ ∧ 0 < c ∧ c ≤ 1/2 ∧ 0 ≤ K ∧ 0 < d ∧
    Tame.rare (EndpointFailure E p S odd hG k ℓ C n δ c K d) ∧
    Placement E p k odd hG ℓ F T S C M δ

variable [Nontrivial G]

include hi hb in
theorem fixed_pivot (sur : Function.Surjective ℓ) :
    ∃ C ∈ cyclicSubgroups G, C.map ℓ = ⊤ ∧
    ∃ n : ℕ, Nat.card C = p.val^(n+1) ∧ k+1 ≤ n+1 ∧
      (AtPivot E p k odd hG ℓ F T S C n →
        ∃ M : ℕ, SilentTests E p k odd ℓ F T ({p} ∪ S) M) := by
  obtain ⟨C,hC,top,n,order,size,sample⟩ :=
    marked_site_sampling E p S odd hG k ℓ hi sur hb
  refine ⟨C,hC,top,n,order,size,?_⟩
  rintro ⟨M,δ,c,K,d,hδ,hc,hc',hK,hd,analytic,place⟩
  exact ⟨M,silent_of_sites E p k odd hG ℓ F T S hb C M δ place
    (sample δ c K d hδ hc hc' hK hd analytic)⟩

end ECPoints.Conductor.Primitive

#print axioms ECPoints.Conductor.Primitive.fixed_pivot
