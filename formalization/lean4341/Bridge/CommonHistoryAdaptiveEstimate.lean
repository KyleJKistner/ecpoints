import Bridge.HaarFiniteTrialTransfer
import Bridge.HaarFiniteTrialSlots
import Bridge.TwistModel

/-!
# A joint finite loss suffices for the marked elementary estimates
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


/-- A single geometric tail after the exceptional and trial losses have
already been charged and summed on the actual history space. -/
def PreparedAt (l M r : ℕ) (X ε : ℝ) : Prop :=
  ∃ (H : Type) (_ : Fintype H)
    (D : PreBits (MarkedSpace G X) H (TrialSlots m l r → Bool)) (active good : H → Prop),
    D.initialLoss (fun φ => dimension ℓ (family E p k hp ℓ) φ = d) = 0 ∧
    Prepared ℓ (family E p k hp ℓ) d m l D active good ∧
    (Support.mass D.weight (fun h => ¬good h) : ℝ) ≤ ε +
      ∑ t : Target d m, ((t.order * l : ℕ) : ℝ) * (1 - 1 / (2 * (M:ℝ))) ^ r

/-- The degree cap can depend on the number of columns. The small
overhead can depend on the number of attempts. -/
def PreparedEstimate : Prop :=
  ∀ l : ℕ, 0 < l → ∃ M : ℕ, 0 < M ∧ ∀ r : ℕ, 0 < r →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, PreparedAt E p hp k ℓ d m l M r X ε

def PreparedEstimates (G : Type) [CommGroup G] [Fintype G] : Prop :=
  ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))), Function.Surjective ℓ →
    ∀ d m, 1 ≤ m → PreparedEstimate E p hp k ℓ d m

theorem PreparedAt.mono {l M r : ℕ} {X ε η : ℝ}
    (h : PreparedAt E p hp k ℓ d m l M r X ε) (e : ε ≤ η) :
    PreparedAt E p hp k ℓ d m l M r X η := by
  obtain ⟨H,hH,D,active,good,hz,prep,hc⟩ := h
  exact ⟨H,hH,D,active,good,hz,prep,hc.trans (add_le_add e le_rfl)⟩

theorem PreparedEstimate.of_tendsto
    (h : ∀ l : ℕ, 0 < l → ∃ M : ℕ, 0 < M ∧ ∀ r : ℕ, 0 < r →
      ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ X : ℝ in atTop, PreparedAt E p hp k ℓ d m l M r X (e X)) :
    PreparedEstimate E p hp k ℓ d m := by
  intro l hl
  obtain ⟨M,hM,all⟩ := h l hl
  refine ⟨M,hM,fun r hr ε hε => ?_⟩
  obtain ⟨e,he,hX⟩ := all r hr
  filter_upwards [he.eventually_lt_const hε,hX] with X hs h
  exact h.mono E p hp k ℓ d m hs.le

theorem PreparedAt.marked {l M r : ℕ} {X ε η : ℝ}
    (h : PreparedAt E p hp k ℓ d m l M r X ε)
    (hS : (MarkedSpace G X).Finite) (hN : (MarkedSpace G X).Nonempty)
    (hlt : ε + (PreBits.trialCost (fun t : Target d m => t.order * l)
      (fun _ => r) (fun _ => M) : ℝ) < η) :
    MarkedElementaryArrays ℓ (family E p k hp ℓ) d m l X η := by
  obtain ⟨H,hH,D,active,good,hz,prep,hc⟩ := h
  refine prep.marked ℓ _ d m l D active good hS hN le_rfl ?_
  rw [hz,zero_add]
  rw [PreBits.trialCost] at hlt
  push_cast at hlt hc
  exact hc.trans_lt hlt

#print axioms PreparedEstimate.of_tendsto
#print axioms PreparedAt.marked

end ECPoints.Conductor.HaarFinite
