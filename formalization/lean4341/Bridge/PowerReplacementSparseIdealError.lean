import Bridge.PowerReplacementSparseIdealCount
import Bridge.PowerReplacementSplitCount

/-!
# Normalized prime-ideal and identity errors

The correction in either direction after degree normalization is at most
√t + |S| + log X / log 2, if the external radical divides an integer in [1,X].
These inequalities have no degree-dependent implied constants.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 130000
namespace ECPoints.Exclusion.Sparse
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits hiding FinPlace
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical Topology
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open IntermediateField
open OAI.NumberTheory.Transcendence.Arith
open IsDedekindDomain
variable (K : IntermediateField ℚ QB) [NumberField K]

theorem rational_count_le {x : ℝ} (hx : 0 ≤ x) :
    ((rationalBelow x).card : ℝ) ≤ x := by
  suffices h : (rationalBelow x).card ≤ ⌊x⌋₊ from
    (Nat.cast_le.mpr h).trans (Nat.floor_le hx)
  rw [← Finset.card_range ⌊x⌋₊]
  apply Finset.card_le_card_of_injOn (fun q : Nat.Primes => q.val - 1)
  · intro q hq
    have h : q.val ≤ ⌊x⌋₊ := Nat.le_floor ((mem_rationalBelow q hx).mp hq)
    apply Finset.mem_range.mpr
    change q.val - 1 < ⌊x⌋₊
    have := q.property.pos
    omega
  · intro q _ r _ h
    apply Subtype.ext
    have := q.property.pos
    have := r.property.pos
    change q.val - 1 = r.val - 1 at h
    omega

variable (S : Finset Nat.Primes) {P : ℕ} {X t : ℝ} (hp : 0 < P)
    (hx : (P : ℝ) ≤ X) (hs : Discriminant.radical S K ∣ P)

include hp hx hs in
theorem support_count_le :
    ((Discriminant.outside S K).card : ℝ) ≤ Real.log X / Real.log 2 := by
  have hl : 2 ^ (Discriminant.outside S K).card ≤ Discriminant.radical S K := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun q _ => q.property.two_le
  have hX : (2 : ℝ) ^ (Discriminant.outside S K).card ≤ X := by
    refine le_trans ?_ hx
    exact_mod_cast hl.trans (Nat.le_of_dvd hp hs)
  have e := Real.log_le_log (by positivity) hX
  rw [Real.log_pow] at e
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr e

variable [IsGalois ℚ K] (ht : 0 ≤ t)

local notation "N₀" => (finrank ℚ K : ℝ)
local notation "I₀" => (Finset.card (frobeniusBelow K (fun z => z = 1) t) : ℝ)
local notation "Q₀" => (Finset.card (primeIdeals K t) : ℝ)
local notation "B₀" => Real.sqrt t + S.card + Real.log X / Real.log 2

include hp hx hs ht in
theorem normalized_error :
    |(Q₀) / (N₀) - (I₀)| ≤ (B₀) := by
  have hd : 0 < (N₀) := Nat.cast_pos.mpr finrank_pos
  obtain ⟨r,hr,br⟩ := ideals_remainder K ht S
  have h' := congrArg (Nat.cast (R := ℝ)) hr
  have b' := Nat.cast_le (α := ℝ) |>.2 br
  push_cast at h' b'
  have eq : (Q₀) / (N₀) - (I₀) = (r : ℝ) / (N₀) := by
    rw [h',add_div,mul_div_cancel_right₀ _ hd.ne',add_sub_cancel_left]
  rw [eq,abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ hd).2
  exact b'.trans (mul_le_mul_of_nonneg_right
    (add_le_add (add_le_add (rational_count_le (Real.sqrt_nonneg t)) le_rfl)
      (support_count_le K S hp hx hs)) hd.le)

include hp hx hs ht in
theorem ideal_to_identity {ε : ℝ}
    (he : |(Q₀) - primeMass t| ≤ (N₀) * ε) :
    PrimeError K (fun z => z = 1) t (ε + (B₀)) := by
  have hd : 0 < (N₀) := Nat.cast_pos.mpr finrank_pos
  have h := normalized_error K S hp hx hs ht
  have e : |(Q₀) / (N₀) - primeMass t / (N₀)| ≤ ε := by
    rw [← sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd,mul_comm]
    exact he
  unfold PrimeError
  rw [ECPoints.PowerLocal.Replacement.Split.identity_main,abs_sub_comm]
  refine (abs_sub_le _ ((Q₀) / (N₀)) _).trans (add_le_add ?_ h)
  rw [abs_sub_comm]
  exact e

include hp hx hs ht in
theorem identity_to_ideal {ε : ℝ}
    (he : PrimeError K (fun z => z = 1) t ε) :
    |(Q₀) - primeMass t| ≤ (N₀) * (ε + (B₀)) := by
  have hd : 0 < (N₀) := Nat.cast_pos.mpr finrank_pos
  unfold PrimeError at he
  rw [ECPoints.PowerLocal.Replacement.Split.identity_main] at he
  rw [mul_comm,← div_le_iff₀ hd,← abs_of_pos hd,← abs_div,sub_div,add_comm]
  exact (abs_sub_le _ (I₀) _).trans (add_le_add (normalized_error K S hp hx hs ht) he)

end ECPoints.Exclusion.Sparse

#print axioms ECPoints.Exclusion.Sparse.rational_count_le
#print axioms ECPoints.Exclusion.Sparse.support_count_le
#print axioms ECPoints.Exclusion.Sparse.normalized_error
#print axioms ECPoints.Exclusion.Sparse.ideal_to_identity
#print axioms ECPoints.Exclusion.Sparse.identity_to_ideal
