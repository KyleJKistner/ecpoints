import Bridge.ProcyclicHarmonicChebot

/-!
# Ordinary prime counts for a rational Galois event

The common center is the actual number of rational primes up to t.
All counts use closed upper endpoints.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter Finset
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open Module

def rationalBelow (t : ℝ) : Finset Nat.Primes :=
  (Finset.range (⌊t⌋₊ + 1)).subtype Nat.Prime

theorem mem_rationalBelow (q : Nat.Primes) {t : ℝ} (ht : 0 ≤ t) :
    q ∈ rationalBelow t ↔ (q.val : ℝ) ≤ t :=
  Finset.mem_subtype.trans (Finset.mem_range.trans
    (Nat.lt_succ_iff.trans (Nat.le_floor_iff ht)))

def primeMass (t : ℝ) : ℝ := (rationalBelow t).card

theorem rationalBelow_mono : Monotone rationalBelow := by
  intro t s h q hq
  exact Finset.mem_subtype.mpr (Finset.mem_range.mpr
    ((Finset.mem_range.mp (Finset.mem_subtype.mp hq)).trans_le
      (Nat.succ_le_succ (Nat.floor_mono h))))

theorem primeMass_diff {a b : ℝ} (h : a ≤ b) :
    primeMass b - primeMass a = ((rationalBelow b \ rationalBelow a).card : ℝ) := by
  have sub := rationalBelow_mono h
  rw [primeMass,primeMass,Finset.card_sdiff_of_subset sub,
    Nat.cast_sub (Finset.card_le_card sub)]

variable (K : IntermediateField ℚ QB) [NumberField K] [IsGalois ℚ K]
    (R : Gal(K/ℚ) → Prop)

def frobeniusBelow (t : ℝ) : Finset Nat.Primes :=
  (rationalBelow t).filter fun q => Unram K q ∧ R (atPrime K q)

theorem mem_frobeniusBelow (q : Nat.Primes) {t : ℝ} (ht : 0 ≤ t) :
    q ∈ frobeniusBelow K R t ↔ (q.val : ℝ) ≤ t ∧ Unram K q ∧ R (atPrime K q) := by
  rw [frobeniusBelow, Finset.mem_filter, mem_rationalBelow q ht]

def PrimeError (t err : ℝ) : Prop :=
  |((frobeniusBelow K R t).card : ℝ) - primeMass t * portionOf R| ≤ err

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.primeMass_diff
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.mem_frobeniusBelow
