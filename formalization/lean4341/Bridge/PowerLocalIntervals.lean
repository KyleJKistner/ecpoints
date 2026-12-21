import Bridge.ConductorBadFields
import Bridge.PowerLocalSelected

/-!
# Coverage of the complete conductor intervals

Use the geometric partition of ConductorBadFields with exponent 1/20.
The union is open on the left and closed at the last complete endpoint.
Its inner bound supplies the interval test for Selected.frequency.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000

namespace ECPoints.PowerLocal.Intervals
open ECPoints.Conductor
open Filter Topology

abbrev indices (X : ℝ) : Finset ℕ :=
  Finset.range (geomCount (Selected.lower X) (X ^ (1 / 4 : ℝ)) ((Real.log X)⁻¹ ^ 2))

abbrev a (X : ℝ) : ℕ → ℝ := geomEnd (Selected.lower X) ((Real.log X)⁻¹ ^ 2)

abbrev b (X : ℝ) (i : ℕ) : ℝ := a X (i + 1)

def selected (X : ℝ) (q : Nat.Primes) : Prop :=
  ∃ i ∈ indices X, a X i < (q.val : ℝ) ∧ (q.val : ℝ) ≤ b X i

/-- The union of the first n intervals, including the case n = 0. -/
theorem cover_iff {H ρ : ℝ} (hH : 0 < H) (hr : 0 ≤ ρ) (n : ℕ) (z : ℝ) :
    (∃ i < n, geomEnd H ρ i < z ∧ z ≤ geomEnd H ρ (i + 1)) ↔
      H < z ∧ z ≤ geomEnd H ρ n := by
  have hm : Monotone (geomEnd H ρ) := by
    intro i j hij
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right hr) hij) hH.le
  induction n with
  | zero => simp [geomEnd]
  | succ n ih =>
    constructor
    · rintro ⟨i, hi, hlo, hup⟩
      exact ⟨(geomEnd_ge_min hH hr i).trans_lt hlo, hup.trans (hm hi)⟩
    · rintro ⟨hlo, hup⟩
      rcases lt_or_ge (geomEnd H ρ n) z with h | h
      · exact ⟨n, Nat.lt_succ_self n, h, hup⟩
      obtain ⟨i, hi, hz⟩ := ih.mpr ⟨hlo, h⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hz⟩

theorem selected_iff (X : ℝ) (q : Nat.Primes) :
    selected X q ↔ Selected.lower X < (q.val : ℝ) ∧ (q.val : ℝ) ≤ a X (indices X).card := by
  simp only [selected, indices, Finset.mem_range, Finset.card_range]
  exact cover_iff (Real.exp_pos _) (sq_nonneg _) _ _

theorem selected_unique {X : ℝ} (hx : 1 < X) {q : Nat.Primes} (hq : selected X q) :
    ∃! i, i ∈ indices X ∧ a X i < (q.val : ℝ) ∧ (q.val : ℝ) ≤ b X i := by
  obtain ⟨i, hi, hl, hu⟩ := hq
  refine ⟨i, ⟨hi, hl, hu⟩, ?_⟩
  rintro j ⟨_, hjl, hju⟩
  have hr : 0 < (Real.log X)⁻¹ ^ 2 := by
    have := Real.log_pos hx
    positivity
  by_contra hne
  exact geomInterval_pairwise_disjoint (Real.exp_pos _) hr hne (q.val : ℝ)
    ⟨hjl, hju, hl, hu⟩

/-- Every prime up to the upper cutoff divided by the endpoint ratio is
covered, provided it is strictly above the lower cutoff. -/
theorem selected_of_inner {X : ℝ} (hx : 1 < X) {q : Nat.Primes}
    (hl : Selected.lower X < (q.val : ℝ))
    (hu : (q.val : ℝ) ≤ X ^ (1 / 4 : ℝ) / (1 + (Real.log X)⁻¹ ^ 2)) :
    selected X q := by
  have hr : 0 < (Real.log X)⁻¹ ^ 2 := by
    have := Real.log_pos hx
    positivity
  have hd : 0 < 1 + (Real.log X)⁻¹ ^ 2 := by positivity
  refine (selected_iff X q).mpr ⟨hl, hu.trans ?_⟩
  rw [div_le_iff₀' hd, indices, Finset.card_range]
  exact (geomInterval_omitted_tail_le (H_min := Selected.lower X)
    (H_max := X ^ (1 / 4 : ℝ)) (Real.exp_pos _) hr).1

/-- The exact test required by Selected.frequency. -/
theorem selected_bounds :
    ∀ᶠ X : ℝ in atTop, ∀ q : Nat.Primes,
      (selected X q → Selected.lower X ≤ (q.val : ℝ)) ∧
      (Selected.lower X < (q.val : ℝ) →
        (q.val : ℝ) ≤ X ^ (1 / 4 : ℝ) / (1 + (Real.log X)⁻¹ ^ 2) → selected X q) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hx q
  exact ⟨fun h => ((selected_iff X q).mp h).1.le, selected_of_inner hx⟩

end ECPoints.PowerLocal.Intervals
