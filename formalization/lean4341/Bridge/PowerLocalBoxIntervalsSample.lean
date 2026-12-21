import Bridge.PowerLocalBoxIntervalsBudget

/-!
# Conditional independence in the intervals of an actual conductor

Extract a box from a sample satisfying the collision and endpoint cuts.
The box is inhabited when the original pairs satisfy their prescribed
tags. Conditional probabilities refer directly to the ambient tame sample.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
namespace ECPoints.PowerLocal.Box
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame Conditioning
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {Y : ℝ}
  (X : ℝ) (x : Sample G S Y) (tag : ↥(occupied X x) → Nat.Primes → G → Prop)

/-- The conditioning event, directly in terms of the observed data. -/
def matched (y : Sample G S Y) : Prop :=
  outside X y = outside X x ∧
  (∀ q ∈ outside X x, Split.value y q = Split.value x q) ∧
  occupied X y = occupied X x ∧ noCollision X y ∧
  (∀ i : ↥(occupied X x), ∀ q ∈ Split.support y,
    interval X i.val q → tag i q (Split.value y q))

/-- The endpoint budget belongs to the box, so all configurations are allowed. -/
def ofSample (hx : 1 < X) (hn : noCollision X x)
    (hb : (x.1.val : ℝ) * (1 + (Real.log X)⁻¹ ^ 2) ^ x.1.val.primeFactors.card ≤ Y) :
    Data G S Y ↥(occupied X x) :=
  intervals X (occupied X x) (outside X x) (Split.value x) tag hx
    (occupied_subset X x) (outside_unselected X x) (outside_valid X x)
    ((endpoint_le X x hx hn).trans hb)

variable (hx : 1 < X) (hn : noCollision X x)
  (hb : (x.1.val : ℝ) * (1 + (Real.log X)⁻¹ ^ 2) ^ x.1.val.primeFactors.card ≤ Y)

theorem fits_ofSample (y : Sample G S Y) :
    (ofSample X x tag hx hn hb).Fits y ↔ matched X x tag y :=
  fits_iff X y _ _ _ tag hx (occupied_subset X x) (outside_unselected X x)
    (outside_valid X x) ((endpoint_le X x hx hn).trans hb)

theorem fits_self_iff :
    (ofSample X x tag hx hn hb).Fits x ↔
      ∀ i, tag i (occupant X x i) (Split.value x (occupant X x i)) := by
  rw [fits_ofSample]
  constructor
  · exact fun h i => h.2.2.2.2 i _ (occupant_spec X x i).1 (occupant_spec X x i).2
  · intro ht
    refine ⟨rfl, fun _ _ => rfl, rfl, hn, ?_⟩
    intro i q hq hr
    rw [← occupant_eq X x hn i hq hr]
    exact ht i

/-- An explicitly inhabited product whenever the tags match the observed pairs. -/
def original (ht : ∀ i, tag i (occupant X x i) (Split.value x (occupant X x i))) :
    (ofSample X x tag hx hn hb).Config :=
  (ofSample X x tag hx hn hb).read ⟨x, (fits_self_iff X x tag hx hn hb).mpr ht⟩

variable (ht : ∀ i, tag i (occupant X x i) (Split.value x (occupant X x i)))

theorem original_pair (i : ↥(occupied X x)) :
    (original X x tag hx hn hb ht i).val =
      (occupant X x i, Split.value x (occupant X x i)) :=
  (ofSample X x tag hx hn hb).read_eq ⟨x, (fits_self_iff X x tag hx hn hb).mpr ht⟩
    (occupant_spec X x i).1 (occupant_spec X x i).2

theorem build_original :
    (ofSample X x tag hx hn hb).build (original X x tag hx hn hb ht) = x :=
  (ofSample X x tag hx hn hb).build_read ⟨x, (fits_self_iff X x tag hx hn hb).mpr ht⟩

include hx hn hb ht in
theorem matched_pos : 0 < prob (matched X x tag) := by
  have : Nonempty (Sample G S Y) := ⟨x⟩
  have : Nonempty (Subtype (matched X x tag)) :=
    ⟨x, (fits_ofSample X x tag hx hn hb x).mp ((fits_self_iff X x tag hx hn hb).mpr ht)⟩
  exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)

include hx hn hb in
def sampleEquiv :
    (∀ i : ↥(occupied X x), ↥(intervalPairs G S X i.val (tag i))) ≃
      Subtype (matched X x tag) :=
  (ofSample X x tag hx hn hb).equiv.trans
    (Equiv.subtypeEquivRight (fits_ofSample X x tag hx hn hb))

include hx hn hb in
theorem sample_rectangle (P : ↥(occupied X x) → Nat.Primes → G → Prop) :
    prob (fun y : Subtype (matched X x tag) =>
      ∀ i : ↥(occupied X x), ∀ q ∈ Split.support y.val,
        interval X i.val q → P i q (Split.value y.val q)) =
      ∏ i : ↥(occupied X x), prob (fun z : ↥(intervalPairs G S X i.val (tag i)) =>
        P i z.val.1 z.val.2) := by
  rw [← prob_equiv (Equiv.subtypeEquivRight (fits_ofSample X x tag hx hn hb))]
  exact (ofSample X x tag hx hn hb).rectangle P

include hx hn hb in
theorem sample_rectangle_ratio (P : ↥(occupied X x) → Nat.Primes → G → Prop) :
    prob (fun y => matched X x tag y ∧
      ∀ i : ↥(occupied X x), ∀ q ∈ Split.support y,
        interval X i.val q → P i q (Split.value y q)) / prob (matched X x tag) =
      ∏ i : ↥(occupied X x), prob (fun z : ↥(intervalPairs G S X i.val (tag i)) =>
        P i z.val.1 z.val.2) := by
  rw [prob_ratio]
  exact sample_rectangle X x tag hx hn hb P

end ECPoints.PowerLocal.Box
