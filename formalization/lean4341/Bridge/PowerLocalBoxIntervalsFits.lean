import Bridge.PowerLocalBoxIntervals

/-!
# Reading occupied intervals and outside data from a conductor sample

Equality of these data, absence of interval collisions and the prescribed
tags characterize the box. The collision event is exactly the one in the
scalar conductor estimates.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800
namespace ECPoints.PowerLocal.Box
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {Y : ℝ}
  (X : ℝ) (x : Sample G S Y)

def outside : PrimeSet :=
  (Split.support x).filter fun q => ¬Intervals.selected X q

def occupied : Finset ℕ :=
  (Intervals.indices X).filter fun i => ∃ q ∈ Split.support x, interval X i q

abbrev noCollision : Prop :=
  ¬hasIntervalCollision (Intervals.indices X) (Intervals.a X) (Intervals.b X) x.1.val

theorem mem_outside {q : Nat.Primes} :
    q ∈ outside X x ↔ q ∈ Split.support x ∧ ¬Intervals.selected X q :=
  Finset.mem_filter

theorem mem_occupied {i : ℕ} :
    i ∈ occupied X x ↔ i ∈ Intervals.indices X ∧ ∃ q ∈ Split.support x, interval X i q :=
  Finset.mem_filter

theorem occupied_subset : occupied X x ⊆ Intervals.indices X := Finset.filter_subset _ _

theorem outside_unselected (q : Nat.Primes) (hq : q ∈ outside X x) :
    ¬Intervals.selected X q := ((mem_outside X x).mp hq).2

theorem outside_valid (q : Nat.Primes) (hq : q ∈ outside X x) :
    Split.value x q ∈ labels G S q := Split.value_label x ((mem_outside X x).mp hq).1

theorem support_iff_dvd (q : Nat.Primes) : q ∈ Split.support x ↔ q.val ∣ x.1.val := by
  have hn : x.1.val ≠ 0 := by rw [← Split.modulus_support x]; exact (Split.modulus_pos _).ne'
  rw [Split.mem_support, Nat.mem_primeFactors]
  exact ⟨fun h => h.2.1, fun h => ⟨q.property, h, hn⟩⟩

theorem noCollision_iff :
    noCollision X x ↔ ∀ i ∈ Intervals.indices X, ∀ q ∈ Split.support x,
      ∀ r ∈ Split.support x, interval X i q → interval X i r → q = r := by
  constructor
  · intro h i hi q hq r hr hqi hri
    by_contra hne
    exact h ⟨i, hi, q.val, r.val, q.property, r.property, fun e => hne (Subtype.ext e),
      hqi.1, hqi.2, hri.1, hri.2, (support_iff_dvd x q).mp hq, (support_iff_dvd x r).mp hr⟩
  · rintro h ⟨i, hi, p, q, hp, hq, hne, hpl, hpu, hql, hqu, hpd, hqd⟩
    exact hne (congrArg Subtype.val
      (h i hi ⟨p,hp⟩ ((support_iff_dvd x _).mpr hpd) ⟨q,hq⟩
        ((support_iff_dvd x _).mpr hqd) ⟨hpl,hpu⟩ ⟨hql,hqu⟩))

theorem occupied_unique (hn : noCollision X x) {i : ℕ} (hi : i ∈ occupied X x) :
    ∃! q, q ∈ Split.support x ∧ interval X i q := by
  obtain ⟨hi', q, hq, hr⟩ := (mem_occupied X x).mp hi
  exact ⟨q, ⟨hq, hr⟩, fun r h => (noCollision_iff X x).mp hn i hi' r h.1 q hq h.2 hr⟩

variable (O : Finset ℕ) (U : PrimeSet) (v : Nat.Primes → G) (tag : ↥O → Nat.Primes → G → Prop)
  (hx : 1 < X) (ho : O ⊆ Intervals.indices X) (hu : ∀ q ∈ U, ¬Intervals.selected X q)
  (hv : ∀ q ∈ U, v q ∈ labels G S q)
  (hb : (Split.modulus U : ℝ) * (∏ i : ↥O, Intervals.b X i.val) ≤ Y)

/-- Reading a box requires exactly the recorded outside data, its set of
occupied positions, distinct occupied primes and the prescribed tags. -/
theorem fits_iff :
    (intervals X O U v tag hx ho hu hv hb).Fits x ↔
      outside X x = U ∧ (∀ q ∈ U, Split.value x q = v q) ∧
      occupied X x = O ∧ noCollision X x ∧
      (∀ i : ↥O, ∀ q ∈ Split.support x, interval X i.val q → tag i q (Split.value x q)) := by
  rw [fits_intervals_iff]
  constructor
  · rintro ⟨hf, he, hm, ht⟩
    have hU : outside X x = U := by
      ext q
      rw [mem_outside]
      refine ⟨fun h => ?_, fun h => ⟨(hf q h).1, hu q h⟩⟩
      rcases he q h.1 with hu' | ⟨i, hi⟩
      · exact hu'
      · exact False.elim (h.2 ⟨i.val, ho i.property, hi⟩)
    have hO : occupied X x = O := by
      ext i
      rw [mem_occupied]
      constructor
      · rintro ⟨hi, q, hq, hr⟩
        rcases he q hq with hu' | ⟨j, hj⟩
        · exact False.elim (hu q hu' ⟨i, hi, hr⟩)
        · rw [interval_unique hx hi (ho j.property) hr hj]
          exact j.property
      · intro hi
        exact ⟨ho hi, (hm ⟨i, hi⟩).exists⟩
    refine ⟨hU, fun q hq => (hf q hq).2, hO, (noCollision_iff X x).mpr ?_, ht⟩
    intro i hi q hq r hr hqi hri
    have hmO : i ∈ O := hO ▸ (mem_occupied X x).mpr ⟨hi, q, hq, hqi⟩
    exact (hm ⟨i, hmO⟩).unique ⟨hq, hqi⟩ ⟨hr, hri⟩
  · rintro ⟨hU, hv', hO, hn, ht⟩
    refine ⟨fun q h => ⟨?_, hv' q h⟩, ?_, ?_, ht⟩
    · exact ((mem_outside X x).mp (hU.symm ▸ h)).1
    · intro q hq
      by_cases hs : Intervals.selected X q
      · obtain ⟨i, hi, hr⟩ := hs
        have hi' := (mem_occupied X x).mpr ⟨hi, q, hq, hr⟩
        exact .inr ⟨⟨i, hO ▸ hi'⟩, hr⟩
      · exact .inl (hU ▸ (mem_outside X x).mpr ⟨hq, hs⟩)
    · intro i
      exact occupied_unique X x hn (hO.symm ▸ i.property)

end ECPoints.PowerLocal.Box
