import Bridge.PowerLocalBoxCandidates
import Bridge.ConductorConditionalSampling
import Bridge.ProcyclicSamplingGood
import Bridge.Statement

/-!
# Total variation at the first silent position

The endpoints are those of the first occupied interval of type C and
width zero. The reading coordinates are the actual positive-width primes
of nontrivial projected inertia. Their goodness gives the common-field
identity and the conductor factor count bounds their number.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7600
namespace ECPoints.PowerLocal.Box.Silent
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame ECPoints.Statement
open ECPoints.Curve ECPoints.Curve.Sampling ECPoints.Curve.Record Record.Kummer
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open Filter Topology Conditioning
open scoped Classical

section Fiber
variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {Y X : ℝ}
  {x : Sample G S Y} {w : Nat.Primes → ℕ} {C : Subgroup G}
  (A : Silent X x w C)

abbrev left := Intervals.a X A.first.val
abbrev right := Intervals.b X A.first.val

theorem left_lower : Selected.lower X ≤ A.left :=
  geomEnd_ge_min (Real.exp_pos _) (sq_nonneg _) _

theorem right_eq : A.right = (1 + (Real.log X)⁻¹ ^ 2) * A.left :=
  geomEnd_succ _ _ _

variable {V : Type} [CommGroup V]

/-- Values off the width-zero subset do not enter any width sum. -/
def extendReading (R : A.Fiber → V) (z : A.Eligible) : V :=
  if h : A.WidthZero z then R (A.equiv.symm ⟨z,h⟩) else 1

theorem extendReading_eq (R : A.Fiber → V) (y : A.Fiber) :
    A.extendReading R (A.equiv y).val = R y := by
  rw [extendReading, dite_eq_left (A.equiv y).property]
  exact congrArg R (A.equiv.symm_apply_apply y)

theorem sum_transfer (R : A.Fiber → V) (ψ : Conductor.Frequency V) :
    widthSum A.WidthZero (A.extendReading R) ψ =
      ∑' y : A.Fiber, ψ (Additive.ofMul (R y)) := by
  unfold widthSum
  rw [← A.equiv.tsum_eq]
  simp only [A.extendReading_eq]

theorem prob_transfer (R : A.Fiber → V) (v : V) :
    prob (fun y : A.Fiber => R y = v) =
      (Nat.card {z : Subtype A.WidthZero // A.extendReading R z.val = v} : ℝ) /
        Nat.card (Subtype A.WidthZero) := by
  have h := A.uniform (fun z => A.extendReading R z = v)
  simp only [A.extendReading_eq] at h
  exact h

end Fiber

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (n k : ℕ) (hk : k ≤ n + 1) (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)

include hk hp hi in
/-- For every good sample and every actual reading R, the two endpoint
estimates yield the uniform product law up to the requested TV error.
The count N before the width cut uses all eligible pairs of inertia C.
The character sums already range over the conditioned samples. -/
theorem tv_from_endpoints {c K d : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 2)
    (hK : 0 ≤ K) (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {Y : ℝ}
      (x : Sample G S Y) (ℓ : G →* Multiplicative (ZMod (p.val ^ k))) {C : Subgroup G}
      (A : Silent X x (localWidth E p) C)
      (R : A.Fiber → Reading p k (candidates (localWidth E p) ℓ x))
      (s : ℝ) (M N : ℝ → ℝ)
      (F : Conductor.Frequency (Reading p k (candidates (localWidth E p) ℓ x)) → ℝ → ℂ),
      (∀ q, IsBadPrime E p q → q ∈ S) →
      (x.1.val.primeFactors.card : ℝ) ≤ Real.log (Real.log X) ^ 2 →
      0 < s → N A.right - N A.left = s * Nat.card A.Eligible →
      (∀ ψ, F ψ A.right - F ψ A.left =
        (s : ℂ) * ∑' y : A.Fiber, ψ (Additive.ofMul (R y))) →
      d * (A.right - A.left) / Real.log X ≤ M A.right - M A.left →
      (∀ t ∈ ({A.left, A.right} : Finset ℝ), |N t - M t| ≤ K * endpointLoss c X t) →
      (∀ ψ, ∀ t ∈ ({A.left, A.right} : Finset ℝ),
        ‖F ψ t - (M t : ℂ) * widthMean (quietMass E p n) ψ‖ ≤ K * endpointLoss c X t) →
      (∑ v, |prob (fun y : A.Fiber => R y = v) -
        1 / ((p.val : ℝ) ^ k) ^ (candidates (localWidth E p) ℓ x).card|) / 2 < δ := by
  filter_upwards [silent_site_from_endpoints.{0} E p n k hk hp hi (C := 0) hc hc' hK hd hδ]
    with X hX
  intro G _ _ S Y x ℓ C A R s M N F hbad hcard hs hn hf hm hN hF
  let U := candidates (localWidth E p) ℓ x
  have hfield : common E p n k U = cut (level p n) := by
    apply common_good E p n k hk U hp
    intro q hq
    have hu := candidate_outside (localWidth E p) ℓ x hq
    exact ⟨fun e => hu (hbad q (.inl e)), by_contra fun e => hu (hbad q (.inr e))⟩
  have hu : (U.card : ℝ) ≤ Real.log (Real.log X) ^ 2 + 0 := by
    rw [add_zero]
    exact (Nat.cast_le.mpr (candidates_card_le (localWidth E p) ℓ x)).trans hcard
  have h := hX A.left A.right U A.Eligible A.WidthZero (A.extendReading R)
    s M N F A.left_lower A.right_eq hfield hu hs hn
    (fun ψ => by rw [A.sum_transfer]; exact hf ψ) hm hN hF
  simp only [A.prob_transfer R]
  exact h.2

end ECPoints.PowerLocal.Box.Silent
