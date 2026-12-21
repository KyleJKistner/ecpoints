import Bridge.HaarFiniteCentralCount
import Bridge.ConductorCuts

/-!
# Removing the two extreme prime ranges

The scalar probability that the number of noncentral prime factors reaches
any fixed positive multiple of log log X tends to zero. Pointwise, this same
number bounds the error on restricting a labeled count to the central range.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6000
namespace ECPoints.PowerLocal.Extreme
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame
open Filter Topology
open scoped Classical

def omitted (X : ℝ) (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun p => (p : ℝ) < scale X ∨ X ^ (1 / scale X) < (p : ℝ)

def count (X : ℝ) (m : ℕ) : ℝ := (omitted X m).card

theorem count_nonneg (X : ℝ) (m : ℕ) : 0 ≤ count X m := Nat.cast_nonneg _

theorem mem_omitted (X : ℝ) (m : ℕ) (q : Nat.Primes) :
    q.val ∈ omitted X m ↔ q.val ∈ m.primeFactors ∧ ¬Central X q := by
  rw [omitted, Finset.mem_filter]
  change _ ↔ _ ∧ ¬(scale X ≤ (q.val : ℝ) ∧ (q.val : ℝ) ≤ X ^ (1 / scale X))
  rw [not_and_or, not_le, not_le]

theorem tendsto_event (G : Type*) [Group G] [Fintype G] [Nontrivial G]
    (S : PrimeSet) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun X => eventProb G S X (fun m => δ * scale X ≤ count X m)) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := weightedExp_extreme_primes_le G S
  have h₁ : Tendsto (fun X => 1 / scale X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop scale_top
  have h₂ : Tendsto (fun X => Real.log (scale X) / scale X) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp scale_top
  have hbound : Tendsto (fun X => C * (1 + Real.log (scale X)) / (δ * scale X))
      atTop (𝓝 0) := by
    simpa only [← add_div, div_mul_div_comm, zero_add, mul_zero] using
      (h₁.add h₂).const_mul (C / δ)
  refine squeeze_zero' (Eventually.of_forall fun X => eventProb_nonneg G S X _) ?_ hbound
  filter_upwards [hC, scale_top.eventually_gt_atTop 0] with X hx ht
  have hp := mul_pos hδ ht
  exact (eventProb_markov G S X (count_nonneg X) hp).trans
    (div_le_div_of_nonneg_right hx hp.le)

/-- Central primes satisfying an arbitrary test, for example a width and
a specified interval. The finite enumeration includes both endpoints. -/
def window (P : ℝ → Nat.Primes → Prop) (X : ℝ) : PrimeSet :=
  ((Finset.range (⌊X ^ (1 / scale X)⌋₊ + 1)).subtype Nat.Prime : PrimeSet).filter
    (fun q => Central X q ∧ P X q)

theorem mem_window (P : ℝ → Nat.Primes → Prop) (X : ℝ) (q : Nat.Primes) :
    q ∈ window P X ↔ Central X q ∧ P X q := by
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr
    ⟨Finset.mem_subtype.mpr (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_floor h.1.2))), h⟩⟩

variable {G : Type} [CommGroup G] [Fintype G] (S : PrimeSet)
  (P : ℝ → Nat.Primes → Prop) (A : ℝ → Nat.Primes → Finset G)

/-- Count label hits at all actual prime factors satisfying P. -/
def allCount (X : ℝ) (x : Sample G S X) : ℝ :=
  ((Split.support x).filter fun q => P X q ∧ Split.value x q ∈ A X q).card

/-- Evaluate the unrestricted count directly on the original dependent
label tuple, without extending it by the identity. -/
theorem allCount_eq_card (X : ℝ) (x : Sample G S X) :
    allCount S P A X x =
      ((x.1.val.primeFactors.attach.filter fun i =>
        P X (prime i) ∧ (x.2 i).val ∈ A X (prime i)).card : ℝ) := by
  have hi : Function.Injective (@prime x.1.val) := by
    intro a b h
    exact Subtype.ext (congrArg (fun q : Nat.Primes => q.val) h)
  rw [allCount, Split.support, Finset.filter_image, Finset.card_image_of_injective _ hi]
  apply congrArg (fun t : Finset ↥x.1.val.primeFactors => (t.card : ℝ))
  ext i
  simp only [Finset.mem_filter, Split.value_factor]

theorem centralFamily
    (ha : ∀ᶠ X in atTop, ∀ q, Central X q → P X q → A X q ⊆ labels G S q) :
    CentralFamily S (window P) A where
  window := Eventually.of_forall fun X q hq => ((mem_window P X q).mp hq).1
  allowed := ha.mono fun X hx q hq => by
    obtain ⟨hc, hp⟩ := (mem_window P X q).mp hq
    exact hx q hc hp

variable (I : ℝ → PrimeSet) {X : ℝ}

private theorem hit_support {q : Nat.Primes} (ha : A X q ⊆ labels G S q)
    (x : Sample G S X) (hx : hit S A X q x) : q ∈ Split.support x := by
  have he := ha hx
  by_cases hs : q ∈ S
  · simp [labels, hs] at he
  · rw [labels, ite_eq_right hs] at he
    exact (Split.value_ne_one_iff x q).mp (Finset.mem_filter.mp he).2.1

/-- It is enough that the window captures the central primes satisfying
the test among the actual factors of this sample. -/
theorem abs_sub_le_on_support (x : Sample G S X)
    (hi : ∀ q ∈ Split.support x, q ∈ I X ↔ Central X q ∧ P X q)
    (ha : ∀ q ∈ I X, A X q ⊆ labels G S q) :
    |observedCount S I A X x - allCount S P A X x| ≤ count X x.1.val := by
  let s := (I X).filter fun q => hit S A X q x
  let u := (Split.support x).filter fun q => P X q ∧ Split.value x q ∈ A X q
  have hsu : s ⊆ u := by
    intro q hq
    obtain ⟨hw, hx⟩ := Finset.mem_filter.mp hq
    have hq := hit_support S A (ha q hw) x hx
    exact Finset.mem_filter.mpr ⟨hq, ((hi q hq).mp hw).2, hx⟩
  have he : (u \ s).card ≤ (omitted X x.1.val).card := by
    apply Finset.card_le_card_of_injOn (fun q : Nat.Primes => q.val)
    · intro q hq
      obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hs, hp, hx⟩ := Finset.mem_filter.mp hu
      exact (mem_omitted X x.1.val q).mpr ⟨(Split.mem_support x q).mp hs,
        fun hc => hn (Finset.mem_filter.mpr ⟨(hi q hs).mpr ⟨hc, hp⟩, hx⟩)⟩
    · exact fun _ _ _ _ h => Subtype.ext h
  rw [observedCount, ApproxCounts.count_eq_card]
  change |(s.card : ℝ) - u.card| ≤ count X x.1.val
  have hle := Finset.card_le_card hsu
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle)),
    ← Nat.cast_sub hle, ← Finset.card_sdiff_of_subset hsu]
  exact Nat.cast_le.mpr he

theorem abs_sub_le (x : Sample G S X)
    (hi : ∀ q, q ∈ I X ↔ Central X q ∧ P X q)
    (ha : ∀ q ∈ I X, A X q ⊆ labels G S q) :
    |observedCount S I A X x - allCount S P A X x| ≤ count X x.1.val :=
  abs_sub_le_on_support S P A I x (fun q _ => hi q) ha

theorem abs_sub_le_window (x : Sample G S X)
    (ha : ∀ q ∈ window P X, A X q ⊆ labels G S q) :
    |observedCount S (window P) A X x - allCount S P A X x| ≤ count X x.1.val :=
  abs_sub_le S P A (window P) x (mem_window P X) ha

end ECPoints.PowerLocal.Extreme
