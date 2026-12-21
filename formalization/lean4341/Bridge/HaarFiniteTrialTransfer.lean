import Bridge.HaarFinitePrepared
import Bridge.HaarFiniteNormalization

/-!
# From target-wise adaptive losses to the Fourier estimate

Fix columns, then choose trials, then allowed overhead and finally the
conductor cutoff. The degree bounds are independent of the trial count.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite

open ECPoints.Statement Selmer Filter
open scoped Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
    {G : Type} [CommGroup G] [Fintype G] {k : ℕ}
    (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
    (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
    (d m : ℕ)

/-- Target-wise searches on the same paired histories. -/
def TrialAt (l : ℕ) (s M : Target d m → ℕ) (n : ℕ) (X τ : ℝ) : Prop :=
  ∃ (H B : Type) (_ : Fintype H) (_ : Fintype B) (_ : Nonempty B)
    (D : PreBits (MarkedSpace G X) H B) (active discard : H → Prop)
    (found fail : Target d m → H → Prop) (err : Target d m → ℚ),
    Prepared ℓ twist d m l D active (survives active discard found) ∧
    (∀ t h, ¬discard h → active h → ¬found t h → fail t h) ∧
    (∀ t, Support.mass D.weight (fail t) ≤
      err t + (s t : ℚ) * (1 - 1 / (2 * (M t : ℚ))) ^ n) ∧
    D.initialLoss (fun φ => dimension ℓ twist φ = d) +
      ((Support.mass D.weight discard + ∑ t, err t : ℚ) : ℝ) < τ

theorem TrialAt.marked {l : ℕ} {s M : Target d m → ℕ} {n : ℕ} {X τ η : ℝ}
    (h : TrialAt ℓ twist d m l s M n X τ)
    (hS : (MarkedSpace G X).Finite) (hN : (MarkedSpace G X).Nonempty)
    (hη : τ + (PreBits.trialCost s (fun _ => n) M : ℝ) ≤ η) :
    MarkedElementaryArrays ℓ twist d m l X η := by
  obtain ⟨H, B, _, _, _, D, active, discard, found, fail, err,
    hprep, hcover, hcost, hloss⟩ := h
  refine markedElementaryArrays_of_failures ℓ twist d m l D active discard found hprep
    hS hN fail hcover (fun t => err t + (s t : ℚ) * (1 - 1 / (2 * (M t : ℚ))) ^ n)
    hcost ?_
  rw [Finset.sum_add_distrib, ← add_assoc, Rat.cast_add, ← add_assoc]
  exact (add_lt_add_left hloss _).trans_le hη

/-- The archive's sampling estimate on every eligible observation fibre
supplies the geometric terms without any extra target-specific error. -/
theorem trialAt_of_sampling {l : ℕ} {X τ : ℝ} {H B J : Type}
    [Fintype H] [Fintype B] [Nonempty B] [Fintype J]
    (D : PreBits (MarkedSpace G X) H B) (active discard : H → Prop)
    (hS : (MarkedSpace G X).Finite) (P : Target d m → Trials.Search H J)
    (s M : Target d m → ℕ) (n : ℕ) (hM : ∀ t, 0 < M t)
    (adapt : ∀ t, (P t).Adapted (s t) n)
    (sample : ∀ t, (P t).Sampling (D.law hS) (s t) n (M t))
    (covers : ∀ t, (P t).Covers (s t) n active discard)
    (h : Prepared ℓ twist d m l D active
      (survives active discard (fun t => (P t).found (s t) n)))
    (hloss : D.initialLoss (fun φ => dimension ℓ twist φ = d) +
      (Support.mass D.weight discard : ℝ) < τ) :
    TrialAt ℓ twist d m l s M n X τ := by
  refine ⟨H, B, inferInstance, inferInstance, inferInstance, D, active, discard,
    fun t => (P t).found (s t) n,
    fun t x => (P t).enter x ∧ ¬(P t).found (s t) n x ∧ ¬(P t).interrupted (s t) n x,
    fun _ => 0, h, ?_, ?_, by simpa only [Finset.sum_const_zero, add_zero] using hloss⟩
  · intro t x hx ha hf
    exact ⟨(covers t x ha hx).1, hf, (covers t x ha hx).2⟩
  · intro t
    rw [zero_add]
    have hb := Trials.rate_le_one (hM t)
    refine ((P t).exhaustion_bound (D.law hS) (adapt t)
      ((P t).lower_of_sampling (D.law hS) (sample t)) hb).trans ?_
    exact mul_le_of_le_one_right
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hb) _))
      ((D.law hS).mass_le_one _)

/-- Arbitrarily large numbers of columns and trials suffice. The sizes s
and bounds M must be independent of the number of trials and the cutoff. -/
def TrialInput : Prop :=
  ∃ᶠ l : ℕ in atTop, ∃ s M : Target d m → ℕ, (∀ t, 0 < M t) ∧
    ∃ᶠ n : ℕ in atTop, ∀ τ : ℝ, 0 < τ → ∀ᶠ X : ℝ in atTop,
      TrialAt ℓ twist d m l s M n X τ

theorem elementaryInput_of_trials
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    (hNE : ∀ᶠ X : ℝ in atTop, (MarkedSpace G X).Nonempty)
    (h : TrialInput ℓ twist d m) : ElementaryInput ℓ twist d m := by
  refine h.mono fun l hl η hη => ?_
  obtain ⟨s, M, hM, hn⟩ := hl
  obtain ⟨n, hc, hsmall⟩ := (hn.and_eventually
    (PreBits.trialCost_eventually_lt s M hM (half_pos hη))).exists
  filter_upwards [hc (η / 2) (half_pos hη), hNE] with X hX hN
  exact hX.marked ℓ twist d m (markedSpace_finite hKW X) hN
    ((add_le_add le_rfl hsmall.le).trans (add_halves η).le)

theorem quotient_fourier_of_trials (hp : 3 ≤ p.val)
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    (hNE : ∀ᶠ X : ℝ in atTop, (MarkedSpace G X).Nonempty)
    (h : TrialInput ℓ twist d m) :
    letI := quotientGroup p k d m
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      MarkedFourierEstimate ℓ twist (quotientCodes p k d m) X ε :=
  quotient_fourier_of_elementary ℓ twist d m hp hKW
    (elementaryInput_of_trials ℓ twist d m hKW hNE h)

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.TrialAt.marked
#print axioms ECPoints.Conductor.HaarFinite.trialAt_of_sampling
#print axioms ECPoints.Conductor.HaarFinite.elementaryInput_of_trials
#print axioms ECPoints.Conductor.HaarFinite.quotient_fourier_of_trials
