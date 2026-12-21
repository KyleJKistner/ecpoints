import Bridge.PowerReplacementSilentInterval

/-!
# From cumulative complete-splitting counts to the raw interval

We delete precisely the fixed excluded places in both prefix sums,
and take the same strict lower endpoint as the marked sample.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
open Positions Selmer.Support
open ECPoints.Conductor ECPoints.Conductor.HaarFinite
open ECPoints.Statement
open ConductorBands.SilentBand
namespace Split

variable (p : Nat.Primes) (T : PrimeSet) (L : IntermediateField ℚ QB)

def eligible (t : ℝ) : PrimeSet :=
  ((Finset.range (⌊t⌋₊ + 1)).subtype Nat.Prime : PrimeSet).filter
    fun q => q ∉ ({p} ∪ T : PrimeSet)

theorem mem_eligible (q : Nat.Primes) {t : ℝ} (ht : 0 ≤ t) :
    q ∈ eligible p T t ↔ (q.val : ℝ) ≤ t ∧ q ∉ ({p} ∪ T : PrimeSet) := by
  constructor
  · intro h
    obtain ⟨hq,h₁⟩ := Finset.mem_filter.mp h
    exact ⟨(Nat.le_floor_iff ht).mp
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_subtype.mp hq))),h₁⟩
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_subtype.mpr
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h.1))),h.2⟩

/-- The degree-normalized cumulative splitting count. -/
def cumulative (t : ℝ) : ℝ :=
  ((finrank ℚ L : ℚ) * ∑ q ∈ eligible p T t, if All L q then (1 : ℚ) else 0 : ℚ)

variable {X : ℝ} {i : ℕ}

theorem endpoints (hx : 1 < X) (hi : i ∈ Intervals.indices X) :
    Selected.lower X ≤ Intervals.a X i ∧ 1 < Intervals.a X i ∧
    Intervals.a X i ≤ Intervals.b X i ∧ Intervals.b X i ≤ X := by
  have h := Real.log_pos hx
  have hmin : 0 < Selected.lower X := Real.exp_pos _
  have hr : 0 < (Real.log X)⁻¹ ^ 2 := by positivity
  have hl := geomEnd_ge_min hmin hr.le i
  have hone : 1 < Selected.lower X := Real.one_lt_exp_iff.mpr (by positivity)
  have lo := hone.trans_le hl
  refine ⟨hl,lo,?_,?_⟩
  · rw [Intervals.b, Intervals.a, geomEnd_succ]
    exact le_mul_of_one_le_left (zero_lt_one.trans lo).le (le_add_of_nonneg_right hr.le)
  · have hj : i < geomCount (Selected.lower X) (X ^ (1 / 4 : ℝ))
        ((Real.log X)⁻¹ ^ 2) := Finset.mem_range.mp hi
    apply le_trans _ (Real.rpow_le_self_of_one_le hx.le (by norm_num : (1 / 4 : ℝ) ≤ 1))
    apply geomEnd_succ_le_max hmin _ hr hj
    have one : 1 ≤ geomCount (Selected.lower X) (X ^ (1 / 4 : ℝ))
        ((Real.log X)⁻¹ ^ 2) := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hj)
    have hp := Real.log_pos (lt_add_of_pos_right 1 hr)
    have hu := (le_div_iff₀ hp).mp ((Nat.one_le_floor_iff _).mp one)
    have ht : 0 < Real.log (X ^ (1 / 4 : ℝ) / Selected.lower X) :=
      (mul_pos zero_lt_one hp).trans_le hu
    have hx' := zero_lt_one.trans hx
    have hratio : 0 ≤ X ^ (1 / 4 : ℝ) / Selected.lower X := by positivity
    simpa only [one_mul] using (le_div_iff₀ hmin).mp ((Real.log_pos_iff hratio).mp ht).le

theorem cumulative_diff (hx : 1 < X) (hi : i ∈ Intervals.indices X) (e : ℚ) :
    cumulative p T L (Intervals.b X i) - cumulative p T L (Intervals.a X i) =
      ((rawBand p T X i e).count L : ℝ) := by
  obtain ⟨_,ho,hab,_⟩ := endpoints hx hi
  have ha := (zero_lt_one.trans ho).le
  have hb := ha.trans hab
  have sub : eligible p T (Intervals.a X i) ⊆ eligible p T (Intervals.b X i) := by
    intro q hq
    obtain ⟨h₁,h₂⟩ := (mem_eligible p T q ha).mp hq
    exact (mem_eligible p T q hb).mpr ⟨h₁.trans hab,h₂⟩
  have hd : eligible p T (Intervals.b X i) \ eligible p T (Intervals.a X i) =
      region p T X i := by
    ext q
    rw [Finset.mem_sdiff,mem_eligible p T q ha,mem_eligible p T q hb,mem_region]
    unfold Box.interval
    constructor
    · rintro ⟨⟨hr,hq⟩,hne⟩
      exact ⟨⟨lt_of_not_ge (fun e => hne ⟨e,hq⟩),hr⟩,hq⟩
    · rintro ⟨⟨h,hr⟩,hq⟩
      exact ⟨⟨hr,hq⟩,fun e => h.not_ge e.1⟩
  rw [cumulative, cumulative, ← Rat.cast_sub, ← mul_sub, ← Finset.sum_sdiff_eq_sub sub, hd]
  rfl

end Split
end ECPoints.PowerLocal.Replacement
#print axioms ECPoints.PowerLocal.Replacement.Split.cumulative_diff
