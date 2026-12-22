import Bridge.PowerReplacementRationalLevel

/-!
# From rational events back to ordinary prime-ideal counts

The converse needs only the level sets of the permutation character of
one subgroup H. It holds for every subgroup H, with no cyclicity or
normality restriction.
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

theorem mass_invariant (g a : Gal(M/ℚ)) :
    mass M t (a⁻¹ * g * a) = mass M t g := by
  simp only [mass,conjugators_right]

theorem bound_of_rational (h : RationalError M t ε) (H : Subgroup Gal(M/ℚ)) :
    |total (mass M t) H| ≤ ε := by
  apply total_bound H _ (mass_invariant M)
  intro j
  rw [stable_mass _ _ _ (level_stable H j)]
  exact h _ (level_stable H j) (level_generators H j)

include hp hx hs ht

theorem ideals_of_rational (h : RationalError M t ε) (H : Subgroup Gal(M/ℚ))
    [NumberField (fixed M H)] : IdealError (fixed M H) t (ε + (B₀)) := by
  have hd : 0 < (finrank ℚ (fixed M H) : ℝ) := Nat.cast_pos.mpr finrank_pos
  have q := subgroup_correction M S hp hx hs ht H
  have b := sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans q)
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd] at b
  unfold IdealError
  rw [mul_comm,add_comm ε]
  exact b.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (bound_of_rational M h H)) hd.le)

theorem cyclic_of_rational (h : RationalError M t ε) :
    CyclicIdeals M t (ε + (B₀)) :=
  fun H _ _ => ideals_of_rational M S hp hx hs ht h H

end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.mass_invariant
#print axioms ECPoints.Exclusion.PrimeIdeals.bound_of_rational
#print axioms ECPoints.Exclusion.PrimeIdeals.ideals_of_rational
#print axioms ECPoints.Exclusion.PrimeIdeals.cyclic_of_rational
