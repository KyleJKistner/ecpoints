import Bridge.ProcyclicTiltApplyClosed
import Bridge.PowerLOSApplication

/-!
# The same silent pivot estimate also works for the full image
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree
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

open ECPoints.Conductor.Primitive ECPoints.Global.RelativeVariety ECPoints.PowerLocal.Conditioning
open ConductorBands.SilentBand
open Selmer.Support
variable [Nontrivial G]
    (sur : Function.Surjective π) (hi : (residual E p).IsIrreducible)
    (hf : Function.Surjective (residual E p).asGroupHom)

include hG sur hi hf in
theorem full_of_field {g : ℕ} (size : Nat.card G ≤ g)
    (h : FieldEstimate E p g)
    (width : ∀ (S : PrimeSet) (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet)),
      Application.Closed p d π E S hp hG hb) :
    TightAt π (family E p d hp π) := by
  obtain ⟨U,good,F,cut,S,hb,top,c,K,hc,hc',hK,est⟩ := h
  obtain ⟨C,hC,full,n,order,big,use⟩ :=
    Application.tight p d π E S hp hG hb sur hi hf (width S hb)
  have H : InertiaType π C n d := of_full hC order full
  have hn : p.val^(n+1) ≤ g := by
    rw [← order]
    exact (Nat.card_le_card_of_injective _ C.subtype_injective).trans size
  refine use 1 c (Harmonic.Pivot.cost p n * K) 1 one_pos hc hc'
    (mul_nonneg (Harmonic.Pivot.cost_pos p n).le hK) one_pos ?_
  apply site_rare_of_counts E p S hp hG d π F cut 1 top
  filter_upwards [eventually_gt_atTop (1 : ℝ),est] with X hx e
  exact Replacement.Split.prime_of_estimate E p S g F cut hb hp hi d n π H
    (Nat.le_of_succ_le_succ big) hn hx e

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.full_of_field
