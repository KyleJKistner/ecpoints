import Bridge.HaarFiniteTargets
import Bridge.HaarFiniteTrials

/-!
# Marked comparison from successful histories

Only histories retained by the search and lying in the selected dimension
need a matrix presentation or any array. The model on such a history can
be chosen after the searches and before sampling the bits.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite

open ECPoints.Statement Selmer
open scoped Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
    {G : Type} [CommGroup G] [Fintype G] {k : ℕ}
    (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
    (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
    (d m l : ℕ) {X η : ℝ} {H B : Type} [Fintype H]
    (D : PreBits (MarkedSpace G X) H B) (active good : H → Prop)

/-- Pointwise arithmetic evidence on histories surviving all searches. -/
def Prepared : Prop :=
  (∀ h, good h → ∀ b, dimension ℓ twist (D.draw h b) = d ↔ active h) ∧
  ∀ h, good h → active h →
    ∃ (seen : LocalProfile E p k) (code : B → SkewHermMod p k d m),
      (∀ b, profileOf E p k (ℓ.comp (D.draw h b).1) = seen) ∧
      (∀ b, Presents ℓ twist (quotientCodes p k d m) (D.draw h b) (code b)) ∧
      ∀ t : Target d m, RealizesShape t.below l code (t.matrix p)

variable [Fintype B] [Nonempty B]

theorem Prepared.marked (h : Prepared ℓ twist d m l D active good)
    (hS : (MarkedSpace G X).Finite) (hN : (MarkedSpace G X).Nonempty)
    {cost : ℚ} (hcost : Support.mass D.weight (fun h => ¬good h) ≤ cost)
    (hloss : D.initialLoss (fun φ => dimension ℓ twist φ = d) + (cost : ℝ) < η) :
    MarkedElementaryArrays ℓ twist d m l X η := by
  have hchoose (a : {h // good h}) :
      ∃ (seen : LocalProfile E p k) (code : B → SkewHermMod p k d m), active a.1 →
        (∀ b, profileOf E p k (ℓ.comp (D.draw a.1 b).1) = seen) ∧
        (∀ b, Presents ℓ twist (quotientCodes p k d m) (D.draw a.1 b) (code b)) ∧
        ∀ t : Target d m, RealizesShape t.below l code (t.matrix p) := by
    by_cases ha : active a.1
    · obtain ⟨seen, code, hc⟩ := h.2 a.1 a.2 ha
      exact ⟨seen, code, fun _ => hc⟩
    · obtain ⟨b⟩ := ‹Nonempty B›
      exact ⟨profileOf E p k (ℓ.comp (D.draw a.1 b).1), fun _ => 0, fun he => (ha he).elim⟩
  choose seen code hc using hchoose
  refine ⟨{h // good h}, B, inferInstance, inferInstance, D.restrict good code,
    fun a => active a.1, seen, fun a b => h.1 a.1 a.2 b,
    fun a b ha => (hc a ha).1 b, fun a b ha => (hc a ha).2.1 b, ?_,
    fun a ha => (elementaryArrays_iff_targets (code a) l).mpr (hc a ha).2.2⟩
  exact ((D.discarded_le good code hS hN _).trans
    (add_le_add le_rfl (Rat.cast_le.mpr hcost))).trans_lt hloss

variable (discard : H → Prop) (found : Target d m → H → Prop)

/-- Apply an archive estimate separately at each target. A common initial
exceptional set is charged once. -/
theorem markedElementaryArrays_of_failures
    (h : Prepared ℓ twist d m l D active (survives active discard found))
    (hS : (MarkedSpace G X).Finite) (hN : (MarkedSpace G X).Nonempty)
    (fail : Target d m → H → Prop)
    (covers : ∀ t h, ¬discard h → active h → ¬found t h → fail t h)
    (cost : Target d m → ℚ) (hcost : ∀ t, Support.mass D.weight (fail t) ≤ cost t)
    (hloss : D.initialLoss (fun φ => dimension ℓ twist φ = d) +
      ((Support.mass D.weight discard + ∑ t, cost t : ℚ) : ℝ) < η) :
    MarkedElementaryArrays ℓ twist d m l X η :=
  h.marked ℓ twist d m l D active _ hS hN
    (D.failures_le hS active discard found fail covers cost hcost) hloss

/-- A common adaptive sampling space using the simultaneous bound from
Selmer.Trials. Each history contributes to the exceptional event at most once. -/
theorem markedElementaryArrays_of_trials
    (hS : (MarkedSpace G X).Finite) (hN : (MarkedSpace G X).Nonempty)
    {J : Type} [Fintype J] (P : Target d m → Trials.Search H J)
    (s r M : Target d m → ℕ) (hM : ∀ t, 0 < M t)
    (adapt : ∀ t, (P t).Adapted (s t) (r t))
    (sample : ∀ t, (P t).Sampling (D.law hS) (s t) (r t) (M t))
    (covers : ∀ t, (P t).Covers (s t) (r t) active discard)
    (h : Prepared ℓ twist d m l D active
      (survives active discard (fun t => (P t).found (s t) (r t))))
    (hloss : D.initialLoss (fun φ => dimension ℓ twist φ = d) +
      ((Support.mass D.weight discard + PreBits.trialCost s r M : ℚ) : ℝ) < η) :
    MarkedElementaryArrays ℓ twist d m l X η :=
  h.marked ℓ twist d m l D active _ hS hN
    (D.trial_failures_le hS active discard P s r M hM adapt sample covers) hloss

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.Prepared.marked
#print axioms ECPoints.Conductor.HaarFinite.markedElementaryArrays_of_failures
#print axioms ECPoints.Conductor.HaarFinite.markedElementaryArrays_of_trials
