import Bridge.PowerMarkedTest
import Bridge.ProcyclicTiltTight

/-!
# Choosing the comparison from the residual image

In the full image case only the estimates with the deterministic
width-one quota are requested. In the coprime case the tests use
the actual silent cells and full inertia orders. Both alternatives
concern the same original conductor sample.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 8700

namespace ECPoints.Conductor.Primitive
open ECPoints.Statement ECPoints.Curve ECPoints.Global.RelativeVariety
open ECPoints.Global.NorthBridge ECPoints.PowerLocal
open ECPoints.Curve.Sampling.Moments.Counts
open Selmer.Support Filter HaarFinite
open scoped Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G] (hG : IsPGroup p.val G)
  (ℓ : G →* Sampling.Cyclic p (k+1))

/-- The outlier family, cutoff and cap can all depend on the quotient. -/
def SilentInput : Prop :=
  ∃ (U : Type) (good : ℕ → Prop) (F : BadFields U good) (T : ℝ → ℕ)
    (S : PrimeSet) (M : ℕ), (∀ q, MarkedData.bad E p q → q ∈ S) ∧
    Tendsto T atTop atTop ∧ SilentTests E p k hp ℓ F T S M

structure ImageTests : Prop where
  full : Function.Surjective (residual E p).asGroupHom →
    ∃ S : PrimeSet, Tilt.Estimates p k ℓ E S (Tilt.quota p k ℓ E S) hp
  coprime : (¬ p.val ∣ Nat.card (residual E p).asGroupHom.range) →
    SilentInput E p k hp ℓ

variable [Nontrivial G]

include hi hG in
theorem tight_of_images (sur : Function.Surjective ℓ) (h : ImageTests E p k hp ℓ) :
    TightAt ℓ (family E p k hp ℓ) := by
  rcases residual_dichotomy E p hp hi with H | ⟨H,_⟩
  · obtain ⟨S,est⟩ := h.full H
    exact Tilt.tight_quota p k ℓ E S hp hG sur hi H est
  · obtain ⟨U,good,F,T,S,M,covers,top,tests⟩ := h.coprime H
    exact tight_of_silent E p k hp hi hG ℓ F T S covers top tests

end ECPoints.Conductor.Primitive

#print axioms ECPoints.Conductor.Primitive.tight_of_images
