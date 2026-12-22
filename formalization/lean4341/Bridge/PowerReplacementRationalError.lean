import Bridge.PowerReplacementRationalAverage
import Bridge.PowerReplacementSparseIdealError

/-!
# Rational event errors from ordinary prime ideals

It suffices to estimate the prime ideals in fixed fields of cyclic
subgroups. The transfer loses at most the square of the ambient degree,
plus explicit corrections for ramified primes and higher residue degrees.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
namespace ECPoints.Exclusion.PrimeIdeals
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits hiding FinPlace
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open scoped Classical Topology
open Sparse
variable (M : IntermediateField ℚ QB) [NumberField M] [IsGalois ℚ M]
    (S : Finset Nat.Primes) {P : ℕ} {X t ε : ℝ} (hp : 0 < P)
    (hx : (P : ℝ) ≤ X) (hs : Discriminant.radical S M ∣ P) (ht : 0 ≤ t)
local notation "B₀" => Real.sqrt t + S.card + Real.log X / Real.log 2
local notation "N₀" => (finrank ℚ M : ℝ)

def IdealError (K : IntermediateField ℚ QB) [NumberField K] (t ε : ℝ) : Prop :=
  |((primeIdeals K t).card : ℝ) - primeMass t| ≤ finrank ℚ K * ε

def CyclicIdeals (t ε : ℝ) : Prop :=
  ∀ C : Subgroup Gal(M/ℚ), IsCyclic C → ∀ [NumberField (fixed M C)], IdealError (fixed M C) t ε

def RationalError (t ε : ℝ) : Prop :=
  ∀ R : Gal(M/ℚ) → Prop, Stable R → Generators R → PrimeError M R t ε

include hp hx hs ht

theorem subgroup_correction (H : Subgroup Gal(M/ℚ)) [NumberField (fixed M H)] :
    |(((primeIdeals (fixed M H) t).card : ℝ) - primeMass t) / finrank ℚ (fixed M H) -
       total (mass M t) H| ≤ (B₀) := by
  have hd : 0 < (finrank ℚ (fixed M H) : ℝ) := Nat.cast_pos.mpr finrank_pos
  obtain ⟨r,hr,br⟩ := ideals_remainder M (fixed M H) ht (fixed_le M H) S
  have h' := congrArg (Nat.cast (R := ℝ)) hr
  have b' := Nat.cast_le (α := ℝ) |>.2 br
  push_cast at h' b'
  rw [subgroup_mass,h',← sub_div,sub_sub_sub_cancel_right,add_sub_cancel_left,
    abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ hd).2
  exact b'.trans (mul_le_mul_of_nonneg_right
    (add_le_add (add_le_add (rational_count_le (Real.sqrt_nonneg t)) le_rfl)
      (support_count_le M S hp hx hs)) hd.le)

theorem subgroup_bound (H : Subgroup Gal(M/ℚ)) [NumberField (fixed M H)]
    (he : IdealError (fixed M H) t ε) : |total (mass M t) H| ≤ ε + (B₀) := by
  have hd : 0 < (finrank ℚ (fixed M H) : ℝ) := Nat.cast_pos.mpr finrank_pos
  have q := subgroup_correction M S hp hx hs ht H
  rw [abs_sub_comm] at q
  have b := sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans q)
  rw [add_comm ε]
  refine b.trans (add_le_add le_rfl ?_)
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd,mul_comm]
  exact he

theorem rational_of_ideals (he : CyclicIdeals M t ε) :
    RationalError M t ((N₀)^2 * (ε + (B₀))) := by
  have hh : ∀ C : Subgroup Gal(M/ℚ), IsCyclic C → |total (mass M t) C| ≤ ε + (B₀) := by
    intro C hc
    let _ := fixed_number M C
    exact subgroup_bound M S hp hx hs ht C (he C hc)
  have hε := (abs_nonneg _).trans (hh ⊥ inferInstance)
  intro R hR hg
  have h := generator_bound (mass M t) hε hh R hg
  rw [stable_mass M t R hR,IsGalois.card_aut_eq_finrank] at h
  exact h

theorem prime_error {D : ℕ} (hD : finrank ℚ M ≤ D)
    (he : CyclicIdeals M t ε) (R : Gal(M/ℚ) → Prop) (hR : Stable R) (hg : Generators R) :
    PrimeError M R t ((D : ℝ)^2 * (ε + (B₀))) := by
  let _ := fixed_number M (⊥ : Subgroup Gal(M/ℚ))
  have hε := (abs_nonneg _).trans (subgroup_bound M S hp hx hs ht ⊥ (he ⊥ inferInstance))
  exact (rational_of_ideals M S hp hx hs ht he R hR hg).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hD) 2) hε)

end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.subgroup_correction
#print axioms ECPoints.Exclusion.PrimeIdeals.subgroup_bound
#print axioms ECPoints.Exclusion.PrimeIdeals.rational_of_ideals
#print axioms ECPoints.Exclusion.PrimeIdeals.prime_error
