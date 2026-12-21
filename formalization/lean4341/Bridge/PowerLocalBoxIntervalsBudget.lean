import Bridge.PowerLocalBoxIntervalsFits

/-!
# Endpoint product bound on an actual sample

On collision-free conductors the occupied primes and outside primes
partition the support. Replacing occupied primes by the right endpoints
multiplies the conductor by at most the endpoint ratio once per factor.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6500
namespace ECPoints.PowerLocal.Box
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {Y : ℝ}
  (X : ℝ) (x : Sample G S Y)

/-- One supported prime in the interval. It is unique on collision-free samples. -/
def occupant (i : ↥(occupied X x)) : Nat.Primes :=
  ((mem_occupied X x).mp i.property).2.choose

theorem occupant_spec (i : ↥(occupied X x)) :
    occupant X x i ∈ Split.support x ∧ interval X i.val (occupant X x i) :=
  ((mem_occupied X x).mp i.property).2.choose_spec

theorem occupant_eq (hn : noCollision X x) (i : ↥(occupied X x)) {q : Nat.Primes}
    (hq : q ∈ Split.support x) (hi : interval X i.val q) : occupant X x i = q :=
  (occupied_unique X x hn i.property).unique (occupant_spec X x i) ⟨hq, hi⟩

theorem occupant_injective (hx : 1 < X) : Function.Injective (occupant X x) := by
  intro i j h
  exact Subtype.ext (interval_unique hx (occupied_subset X x i.property)
    (occupied_subset X x j.property) (occupant_spec X x i).2 (h.symm ▸ (occupant_spec X x j).2))

theorem occupant_disjoint :
    Disjoint (outside X x) (Finset.univ.image (occupant X x)) := by
  refine Finset.disjoint_left.mpr fun q hq h => ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
  exact outside_unselected X x _ hq
    ⟨i.val, occupied_subset X x i.property, (occupant_spec X x i).2⟩

theorem support_eq (hn : noCollision X x) :
    Split.support x = outside X x ∪ Finset.univ.image (occupant X x) := by
  ext q
  rw [Finset.mem_union, mem_outside, Finset.mem_image]
  constructor
  · intro hq
    by_cases hs : Intervals.selected X q
    · obtain ⟨i, hi, hr⟩ := hs
      let j : ↥(occupied X x) := ⟨i, (mem_occupied X x).mpr ⟨hi, q, hq, hr⟩⟩
      exact .inr ⟨j, Finset.mem_univ _, occupant_eq X x hn j hq hr⟩
    · exact .inl ⟨hq, hs⟩
  · rintro (⟨h, _⟩ | ⟨i, _, rfl⟩)
    · exact h
    · exact (occupant_spec X x i).1

theorem modulus_eq (hx : 1 < X) (hn : noCollision X x) :
    x.1.val = Split.modulus (outside X x) * ∏ i : ↥(occupied X x), (occupant X x i).val := by
  calc
    x.1.val = Split.modulus (Split.support x) := (Split.modulus_support x).symm
    _ = _ := by
      rw [support_eq X x hn, Split.modulus, Finset.prod_union (occupant_disjoint X x),
        Finset.prod_image (occupant_injective X x hx).injOn]
      rfl

theorem occupied_card_le (hx : 1 < X) :
    (occupied X x).card ≤ x.1.val.primeFactors.card := by
  rw [← Fintype.card_coe, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (fun i : ↥(occupied X x) => (occupant X x i).val)
  · exact fun i _ => (Split.mem_support x _).mp (occupant_spec X x i).1
  · exact fun _ _ _ _ h => occupant_injective X x hx (Subtype.ext h)

/-- The loss involves only the number of occupied positions. -/
theorem endpoint_le_occupied (hx : 1 < X) (hn : noCollision X x) :
    (Split.modulus (outside X x) : ℝ) * (∏ i : ↥(occupied X x), Intervals.b X i.val) ≤
      (x.1.val : ℝ) * (1 + (Real.log X)⁻¹ ^ 2) ^ (occupied X x).card := by
  let r : ℝ := 1 + (Real.log X)⁻¹ ^ 2
  have hr : 0 < (Real.log X)⁻¹ ^ 2 := by
    have := Real.log_pos hx
    positivity
  have hu (i : ↥(occupied X x)) :
      Intervals.b X i.val ≤ ((occupant X x i).val : ℝ) * r := by
    rw [mul_comm]
    exact (geomEnd_succ _ _ _).le.trans
      (mul_le_mul_of_nonneg_left (occupant_spec X x i).2.1.le (show 0 ≤ r by unfold r; positivity))
  have he : (Split.modulus (outside X x) : ℝ) *
      (∏ i : ↥(occupied X x), ((occupant X x i).val : ℝ)) = (x.1.val : ℝ) := by
    rw [← Nat.cast_prod, ← Nat.cast_mul]
    exact congrArg (Nat.cast : ℕ → ℝ) (modulus_eq X x hx hn).symm
  have hp : (∏ i : ↥(occupied X x), Intervals.b X i.val) ≤
      ∏ i : ↥(occupied X x), ((occupant X x i).val : ℝ) * r :=
    Finset.prod_le_prod₀ (fun i _ => (geomEnd_pos (Real.exp_pos _) hr (i.val + 1)).le)
      (fun i _ => hu i)
  refine (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    ← mul_assoc, he]

theorem endpoint_le (hx : 1 < X) (hn : noCollision X x) :
    (Split.modulus (outside X x) : ℝ) * (∏ i : ↥(occupied X x), Intervals.b X i.val) ≤
      (x.1.val : ℝ) * (1 + (Real.log X)⁻¹ ^ 2) ^ x.1.val.primeFactors.card :=
  (endpoint_le_occupied X x hx hn).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_right (sq_nonneg _)) (occupied_card_le X x hx))
    (Nat.cast_nonneg _))

end ECPoints.PowerLocal.Box
