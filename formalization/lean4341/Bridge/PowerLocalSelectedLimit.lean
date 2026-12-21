import Bridge.PowerLocalSelected
import Bridge.HaarFiniteFrequencyTransfer

/-!
# Selected interval frequencies at the original cutoff

The sample is taken at Y while the interval test uses the true cutoff cY.
Within the central range for Y, the two tests agree off a closed band
at the lower endpoint. The remaining factors are controlled by the
noncentral count at Y.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
namespace ECPoints.PowerLocal.Selected
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame
open Filter Topology
open scoped Classical

private theorem abs_card_le {s t : PrimeSet} {b : Finset ℕ}
    (h : ∀ q : Nat.Primes, q ∈ s ∨ q ∈ t → q.val ∉ b → (q ∈ s ↔ q ∈ t)) :
    |(s.card : ℝ) - t.card| ≤ b.card := by
  have hle {u v : PrimeSet} (he : ∀ q ∈ u, q ∉ v → q.val ∈ b) :
      (u.card : ℝ) - v.card ≤ b.card := by
    have hd : (u \ v).card ≤ b.card := by
      apply Finset.card_le_card_of_injOn (fun q : Nat.Primes => q.val)
      · intro q hq
        obtain ⟨hu, hv⟩ := Finset.mem_sdiff.mp hq
        exact he q hu hv
      · exact fun _ _ _ _ e => Subtype.ext e
    rw [sub_le_iff_le_add]
    have hu : u.card ≤ b.card + v.card :=
      Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hd _)
    exact_mod_cast hu
  refine abs_sub_le_iff.mpr ⟨hle ?_, hle ?_⟩
  · intro q hs ht
    by_contra hb
    exact ht ((h q (.inl hs) hb).mp hs)
  · intro q ht hs
    by_contra hb
    exact hs ((h q (.inr ht) hb).mpr ht)

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet}
  {I : ℝ → PrimeSet} {A : ℝ → Nat.Primes → Finset G}
  {c : ℝ} (hc : 1 ≤ c) (P : ℝ → Nat.Primes → Prop)
  (ha : ∀ Y q, A Y q ⊆ labels G S q)
  (hi : ∀ᶠ Y : ℝ in atTop, ∀ q : Nat.Primes,
    q ∈ I Y ↔ Central Y q ∧ lower Y < (q.val : ℝ))
  (hp : ∀ᶠ X : ℝ in atTop, ∀ q : Nat.Primes,
    (P X q → lower X ≤ (q.val : ℝ)) ∧
    (lower X < (q.val : ℝ) →
      (q.val : ℝ) ≤ X ^ (1 / 4 : ℝ) / (1 + (Real.log X)⁻¹ ^ 2) → P X q))

include hc ha hi hp

/-- Both lower endpoints are included in the error band, even when c = 1. -/
theorem central_abs_sub_le :
    ∀ᶠ Y : ℝ in atTop, ∀ x : Sample G S Y,
      |observedCount S I A Y x -
        observedCount S (Extreme.window (fun Y => P (c * Y))) A Y x| ≤ count c Y x.1.val := by
  have ht : Tendsto (fun Y : ℝ => c * Y) atTop atTop :=
    tendsto_id.const_mul_atTop (zero_lt_one.trans_le hc)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hi, ht.eventually hp, upper hc]
    with Y hy hI hP hu x
  have hy0 := zero_lt_one.trans_le hy
  have hm : lower Y ≤ lower (c * Y) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow (Real.log_nonneg hy)
      (Real.log_le_log hy0 (le_mul_of_one_le_left hy0.le hc)) (by norm_num))
  rw [observedCount, observedCount, ApproxCounts.count_eq_card, ApproxCounts.count_eq_card,
    count]
  apply abs_card_le
  intro q hq hn
  have hx : hit S A Y q x := hq.elim
    (fun h => (Finset.mem_filter.mp h).2) (fun h => (Finset.mem_filter.mp h).2)
  have hl := ha Y q hx
  have hs : q ∈ Split.support x := by
    by_cases he : q ∈ S
    · simp [labels, he] at hl
    · rw [labels, ite_eq_right he] at hl
      exact (Split.value_ne_one_iff x q).mp (Finset.mem_filter.mp hl).2.1
  have hb : ¬(lower Y ≤ (q.val : ℝ) ∧ (q.val : ℝ) ≤ lower (c * Y)) :=
    fun h => hn (Finset.mem_filter.mpr ⟨(Split.mem_support x q).mp hs, h⟩)
  rw [Finset.mem_filter, Finset.mem_filter, hI, Extreme.mem_window]
  refine and_congr (and_congr_right (fun hcen => ?_)) Iff.rfl
  constructor
  · intro h
    exact (hP q).2 (lt_of_not_ge (fun he => hb ⟨h.le, he⟩)) (hcen.2.trans hu)
  · intro h
    exact lt_of_not_ge fun he => hb ⟨hm.trans ((hP q).1 h), he.trans hm⟩

/-- Transfer a central frequency limit to all labeled conductor factors
in the intervals selected using cY. -/
theorem frequency [Nontrivial G] {γ : ℝ}
    (hf : frequencyLimit (observedCount S I A) γ) :
    frequencyLimit (Extreme.allCount S (fun Y => P (c * Y)) A) γ := by
  have hwin : frequencyLimit (observedCount S (Extreme.window (fun Y => P (c * Y))) A) γ := by
    refine hf.congr (D := count c) (fun _ hd => tendsto_event G S hc hd) ?_
    filter_upwards [central_abs_sub_le hc P ha hi hp] with Y hy x
    exact (hy x).trans (le_add_of_nonneg_right zero_le_one)
  refine hwin.congr (D := Extreme.count) (fun _ hd => Extreme.tendsto_event G S hd) ?_
  refine Eventually.of_forall fun Y x => ?_
  exact (Extreme.abs_sub_le_window S (fun Y => P (c * Y)) A x (fun q _ => ha Y q)).trans
    (le_add_of_nonneg_right zero_le_one)

end ECPoints.PowerLocal.Selected
