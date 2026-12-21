import Bridge.HaarFiniteFrequencyTransfer

/-!
# Whole-conductor counts with an open left endpoint in the central range
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite.Tame
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open Filter Topology Asymptotics
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G]
  {S : PrimeSet} {I : ℝ → PrimeSet} {A : ℝ → Nat.Primes → Finset G}

/-- No prime test is imposed beyond the conditions already in the labels. -/
def wholeCount (S : PrimeSet) (A : ℝ → Nat.Primes → Finset G)
    (X : ℝ) (x : Sample G S X) : ℝ :=
  Extreme.allCount S (fun _ _ => True) A X x

theorem endpoint_error {X : ℝ} (x : Sample G S X)
    (hi : ∀ q, q ∈ I X ↔ Central X q ∧ scale X < (q.val : ℝ)) :
    |observedCount S I A X x -
      observedCount S (Extreme.window (fun _ _ => True)) A X x| ≤ 1 := by
  let s := (I X).filter fun q => hit S A X q x
  let t := (Extreme.window (fun _ _ => True) X).filter fun q => hit S A X q x
  have ht (q : Nat.Primes) : q ∈ t ↔ Central X q ∧ hit S A X q x := by
    simp only [t,Finset.mem_filter,Extreme.mem_window,and_true]
  have hs : s ⊆ t := by
    intro q hq
    obtain ⟨hq,h⟩ := Finset.mem_filter.mp hq
    exact (ht q).mpr ⟨((hi q).mp hq).1,h⟩
  have eq (q : Nat.Primes) (hq : q ∈ t \ s) : (q.val : ℝ) = scale X := by
    obtain ⟨hqt,hqs⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hc,hx⟩ := (ht q).mp hqt
    exact le_antisymm (le_of_not_gt fun h =>
      hqs (Finset.mem_filter.mpr ⟨(hi q).mpr ⟨hc,h⟩,hx⟩)) hc.1
  have h1 : (t \ s).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun q hq r hr => Subtype.ext ?_
    exact Nat.cast_injective (R := ℝ) ((eq q hq).trans (eq r hr).symm)
  rw [observedCount,observedCount,ApproxCounts.count_eq_card,ApproxCounts.count_eq_card]
  change |(s.card : ℝ) - t.card| ≤ 1
  have hle := Finset.card_le_card hs
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle)),
    ← Nat.cast_sub hle,← Finset.card_sdiff_of_subset hs]
  exact_mod_cast h1

theorem frequencyLimit.whole [Nontrivial G] {γ : ℝ}
    (hl : frequencyLimit (observedCount S I A) γ)
    (hi : ∀ᶠ X in atTop, ∀ q, q ∈ I X ↔ Central X q ∧ scale X < (q.val : ℝ))
    (ha : ∀ᶠ X in atTop, ∀ q, A X q ⊆ labels G S q) :
    frequencyLimit (wholeCount S A) γ := by
  apply hl.congr (D := Extreme.count) (fun _ => Extreme.tendsto_event G S)
  filter_upwards [hi,ha] with X hx h
  intro x
  have hp := endpoint_error (A := A) x hx
  have hq := Extreme.abs_sub_le_window S (fun _ _ => True) A x (fun q _ => h q)
  rw [wholeCount,add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add hp hq)

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.endpoint_error
#print axioms ECPoints.Conductor.HaarFinite.Tame.frequencyLimit.whole
