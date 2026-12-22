import Bridge.CommonHistoryAdaptiveEstimate
import Bridge.HaarFiniteSieve

/-!
# Aggregating the simultaneous geometric loss at fixed precision
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7100

namespace ECPoints.Conductor.HaarFinite
open ECPoints.Statement ECPoints.Global.RelativeVariety Selmer Filter
open scoped Classical Topology

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (hp : 3 ≤ p.val)
    {G : Type} [CommGroup G] [Fintype G]
    (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (d m : ℕ)


variable [Nontrivial G] (hG : IsPGroup p.val G)

include hG

/-- The number of attempts is chosen after the column count and before
the conductor cutoff. No uniform error rate in the number of attempts
is needed. -/
theorem PreparedEstimate.columns (h : PreparedEstimate E p hp k ℓ d m)
    (l : ℕ) (hl : 0 < l) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, MarkedElementaryArrays ℓ (family E p k hp ℓ) d m l X η := by
  obtain ⟨M,hM,large⟩ := h l hl
  have bound := PreBits.trialCost_eventually_lt (fun t : Target d m => t.order * l)
    (fun _ => M) (fun _ => hM) (half_pos hη)
  obtain ⟨r,hr,small⟩ := ((eventually_gt_atTop 0).and bound).exists
  have s := Tame.marked_sieve G p hp hG
  filter_upwards [large r hr (η/2) (half_pos hη),s.nonempty] with X hX hN
  exact hX.marked E p hp k ℓ d m (markedSpace_finite s.kw X) hN
    ((add_lt_add_right small _).trans_eq (add_halves η))

theorem PreparedEstimate.elementary (h : PreparedEstimate E p hp k ℓ d m) :
    ElementaryInput ℓ (family E p k hp ℓ) d m :=
  ((eventually_gt_atTop 0).frequently).mono fun l hl =>
    h.columns E p hp k ℓ d m hG l hl

#print axioms PreparedEstimate.columns
#print axioms PreparedEstimate.elementary

end ECPoints.Conductor.HaarFinite
