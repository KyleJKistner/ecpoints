import Bridge.PowerLocalBoxConditional
import Bridge.PowerLocalIntervals

/-!
# Boxes for occupied geometric intervals

An occupied interval is indexed by its original natural number. A tag
may prescribe the width, inertia subgroup, or another condition on a
marked prime. The finite set of eligible pairs lists every such choice.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6500
namespace ECPoints.PowerLocal.Box
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {Y : ℝ}

def interval (X : ℝ) (i : ℕ) (q : Nat.Primes) : Prop :=
  Intervals.a X i < (q.val : ℝ) ∧ (q.val : ℝ) ≤ Intervals.b X i

theorem interval_unique {X : ℝ} (hx : 1 < X) {i j : ℕ} {q : Nat.Primes}
    (hi : i ∈ Intervals.indices X) (hj : j ∈ Intervals.indices X)
    (h : interval X i q) (h' : interval X j q) : i = j :=
  (Intervals.selected_unique hx (q := q) ⟨i, hi, h⟩).unique ⟨hi, h⟩ ⟨hj, h'⟩

def intervalPairs (G : Type) [CommGroup G] [Fintype G] (S : PrimeSet)
    (X : ℝ) (i : ℕ) (P : Nat.Primes → G → Prop) : Finset (Nat.Primes × G) :=
  ((((Finset.range (⌊Intervals.b X i⌋₊ + 1)).subtype Nat.Prime : PrimeSet) ×ˢ
    (Finset.univ : Finset G))).filter fun z =>
      interval X i z.1 ∧ z.2 ∈ labels G S z.1 ∧ P z.1 z.2

theorem mem_intervalPairs {X : ℝ} {i : ℕ} {P : Nat.Primes → G → Prop} {z : Nat.Primes × G} :
    z ∈ intervalPairs G S X i P ↔
      interval X i z.1 ∧ z.2 ∈ labels G S z.1 ∧ P z.1 z.2 := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_subtype.mpr (Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_floor h.1.2))), Finset.mem_univ _⟩

variable (X : ℝ) (O : Finset ℕ) (U : PrimeSet) (v : Nat.Primes → G)
  (tag : ↥O → Nat.Primes → G → Prop) (hx : 1 < X) (ho : O ⊆ Intervals.indices X)
  (hu : ∀ q ∈ U, ¬Intervals.selected X q) (hv : ∀ q ∈ U, v q ∈ labels G S q)
  (hb : (Split.modulus U : ℝ) * (∏ i : ↥O, Intervals.b X i.val) ≤ Y)

def intervals (hx : 1 < X) (ho : O ⊆ Intervals.indices X)
    (hu : ∀ q ∈ U, ¬Intervals.selected X q) (hv : ∀ q ∈ U, v q ∈ labels G S q)
    (hb : (Split.modulus U : ℝ) * (∏ i : ↥O, Intervals.b X i.val) ≤ Y) :
    Data G S Y ↥O where
  region i q := interval X i.val q
  unique {i j q} h h' := Subtype.ext (interval_unique hx (q := q) (ho i.property) (ho j.property) h h')
  U := U
  v := v
  outside {i q} h hr := hu q h ⟨i.val, ho i.property, hr⟩
  valid := hv
  pairs i := intervalPairs G S X i.val (tag i)
  allowed _ _ h := ⟨(mem_intervalPairs.mp h).1, (mem_intervalPairs.mp h).2.1⟩
  b i := Intervals.b X i.val
  upper _ _ h := (mem_intervalPairs.mp h).1.2
  budget := hb

theorem fits_intervals_iff (x : Sample G S Y) :
    (intervals X O U v tag hx ho hu hv hb).Fits x ↔
      (∀ q ∈ U, q ∈ Split.support x ∧ Split.value x q = v q) ∧
      (∀ q ∈ Split.support x, q ∈ U ∨ ∃ i : ↥O, interval X i.val q) ∧
      (∀ i : ↥O, ∃! q, q ∈ Split.support x ∧ interval X i.val q) ∧
      (∀ i : ↥O, ∀ q ∈ Split.support x, interval X i.val q → tag i q (Split.value x q)) := by
  constructor
  · intro h
    exact ⟨h.fixed, h.covered, h.occupied,
      fun i q hq hr => (mem_intervalPairs.mp (h.eligible i q hq hr)).2.2⟩
  · rintro ⟨hfix, hcov, hocc, htag⟩
    exact ⟨hfix, hcov, hocc, fun i q hq hr =>
      mem_intervalPairs.mpr ⟨hr, Split.value_label x hq, htag i q hq hr⟩⟩

end ECPoints.PowerLocal.Box
