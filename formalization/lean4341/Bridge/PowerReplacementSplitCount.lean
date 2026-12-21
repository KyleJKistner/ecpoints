import Bridge.PowerReplacementPrefixMass
import Bridge.PowerReplacementModeCount

/-!
# Degree-normalized cumulative counts from the identity class

For each finite Galois field, the identity class records exactly the
unramified places splitting completely. The degree multiplies both
the prime-count error and the fixed deletion cost.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.PowerLocal.Replacement.Split
open Filter
open scoped Topology Classical
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Module NumberField IntermediateField
variable (p : Nat.Primes) (T : PrimeSet) (L : IntermediateField ℚ QB)
    [NumberField L] [IsGalois ℚ L]
local notation "S₀" => (Singleton.singleton p ∪ T : PrimeSet)

theorem all_iff (q : Nat.Primes) :
    All L q ↔ Unram L q ∧ atPrime L q = 1 := by
  rw [All,unram_iff_fix]
  refine and_congr Iff.rfl ?_
  rw [← IntermediateField.restrictNormalHom_ker,MonoidHom.mem_ker]
  rfl

omit [NumberField L] [IsGalois ℚ L] in
theorem identity_stable : Stable (fun g : Gal(L/ℚ) => g = 1) := by
  intro x y
  change y⁻¹ * x * y = 1 ↔ x = 1
  rw [mul_assoc,inv_mul_eq_one]
  exact ⟨fun h => mul_right_cancel (h.symm.trans (one_mul y).symm),
    fun h => by rw [h,one_mul]⟩

theorem identity_main (μ : ℝ) :
    μ * portionOf (fun g : Gal(L/ℚ) => g = 1) = μ / finrank ℚ L := by
  rw [portionOf,IsGalois.card_aut_eq_finrank]
  simp [div_eq_mul_inv]

variable {t err : ℝ} (ht : 0 ≤ t)

include ht in
theorem all_exact :
    ((eligible p T t).filter (All L)) =
      frobeniusBelow L (fun g => g = 1) t \ (S₀) := by
  ext q
  rw [Finset.mem_filter,mem_eligible p T q ht,all_iff,
    Finset.mem_sdiff,mem_frobeniusBelow _ _ q ht]
  tauto

include ht in
theorem cumulative_exact :
    cumulative p T L t = (finrank ℚ L : ℝ) *
      ((frobeniusBelow L (fun g => g = 1) t \ (S₀)).card : ℝ) := by
  rw [cumulative,← Finset.sum_filter,all_exact p T L ht,Finset.sum_const,
    nsmul_eq_mul,mul_one,Rat.cast_mul,Rat.cast_natCast,Rat.cast_natCast]

include ht in
theorem cumulative_error {D : ℕ} (hd : finrank ℚ L ≤ D)
    (h : PrimeError L (fun g => g = 1) t err) :
    |cumulative p T L t - primeMass t| ≤ (D : ℝ) * (err + (S₀).card) := by
  have b := Pivot.deleted_error (S₀) _ _ (show
    |((frobeniusBelow L (fun g => g = 1) t).card : ℝ) -
      primeMass t * portionOf (fun g : Gal(L/ℚ) => g = 1)| ≤ err from h)
  rw [identity_main] at b
  have hpos : 0 < (finrank ℚ L : ℝ) := Nat.cast_pos.mpr finrank_pos
  rw [cumulative_exact p T L ht]
  have c := mul_le_mul (Nat.cast_le.mpr hd) b (abs_nonneg _) (Nat.cast_nonneg (α := ℝ) D)
  rw [← abs_of_pos hpos,← abs_mul,abs_of_pos hpos,mul_sub,
    mul_div_cancel₀ _ hpos.ne'] at c
  exact c

end ECPoints.PowerLocal.Replacement.Split

#print axioms ECPoints.PowerLocal.Replacement.Split.all_iff
#print axioms ECPoints.PowerLocal.Replacement.Split.identity_main
#print axioms ECPoints.PowerLocal.Replacement.Split.cumulative_exact
#print axioms ECPoints.PowerLocal.Replacement.Split.cumulative_error
