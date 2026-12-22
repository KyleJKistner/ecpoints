import Bridge.ProcyclicTiltApplyRare

/-!
# A single width-one input for every admissible silent pivot
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application
open Filter Finset
open scoped Topology Classical



open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000


open ECPoints.Exclusion ECPoints.Drift
open ECPoints.Curve.Record (Cycle UnramClass classes)
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))

open ECPoints.Conductor.Primitive ECPoints.Global.RelativeVariety ECPoints.PowerLocal.Conditioning
local notation "D₁" => ((Fourier.size p d (Nat.card G)) : ℝ)
local notation "S₃" => (singleton p ∪ S : PrimeSet)

/-- Simultaneous width-one estimates. The constants are uniform in
the pivot type and cutoff, but the negligible event need not be. -/
def Closed : Prop :=
  ∃ c M : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 0 ≤ M ∧ ∀ C δ,
    rare (Interval.OrdinaryFailure p d π E S hp hG hb C δ (D₁) c M)

variable [Nontrivial G] (sur : Function.Surjective π)
    (hi : (residual E p).IsIrreducible)
    (hf : Function.Surjective (residual E p).asGroupHom)

include hi in
theorem closed {D : ℕ} (cap : Modes.degreeCap E p d (Nat.card G) ≤ D)
    (W : RationalLaw D) : Closed p d π E S hp hG hb :=
  rare_error p d π E S hp hG hb cap W hi
    (diagonal p hp hG _ Limits.threshold Limits.threshold_top)

include sur hi hf

theorem site (h : Closed p d π E S hp hG hb) (C : Subgroup G) (δ : ℝ)
    (tv : ∀ ε : ℝ, 0 < ε → rare (fun X (φ : ↥(MarkedSpace G X)) =>
      ¬SiteSuccess E p S hp hG d π C δ ε X φ)) :
    TightAt π (family E p d hp π) := by
  obtain ⟨c,M,hc,hc',hm,hh⟩ := h
  have hD : 0 < (D₁) := Nat.cast_pos.mpr (Fourier.size_pos p d Nat.card_pos)
  exact Interval.tight p d π E S hp hG hb C δ hD hc hc' hm one_pos sur hi hf
    (Interval.regular p d π E S hp hG hb C δ (hh C δ)) tv

theorem tight (h : Closed p d π E S hp hG hb) :
    ∃ C ∈ cyclicSubgroups G, C.map π = ⊤ ∧
    ∃ n : ℕ, Nat.card C = p.val^(n+1) ∧ d+1 ≤ n+1 ∧
    ∀ δ c₀ M₀ γ₀ : ℝ, 0 < δ → 0 < c₀ → c₀ ≤ 1/2 → 0 ≤ M₀ → 0 < γ₀ →
      rare (EndpointFailure E p S hp hG d π C n δ c₀ M₀ γ₀) →
      TightAt π (family E p d hp π) := by
  obtain ⟨c,M,hc,hc',hm,hh⟩ := h
  obtain ⟨C,hC,full,n,hn,hk,th⟩ := Interval.ordinary p d π E S hp hG hb sur hi hf
  refine ⟨C,hC,full,n,hn,hk,?_⟩
  intro δ c₀ M₀ γ₀ hδ hc₀ hc₁ hM₀ hγ₀ silent
  exact th δ c₀ M₀ γ₀ hδ hc₀ hc₁ hM₀ hγ₀ silent (D₁) c M
    (Nat.cast_pos.mpr (Fourier.size_pos p d Nat.card_pos)) hc hc' hm (hh C δ)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.Closed
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.closed
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.site
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.tight
