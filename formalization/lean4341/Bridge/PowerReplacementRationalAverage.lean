import Bridge.PowerReplacementRationalFrobenius
import Bridge.PowerReplacementRationalRemainder
import Bridge.PowerReplacementRationalInversion

/-!
# A common discrepancy on Gal(M/ℚ)

We average the chosen Frobenius at each unramified prime over conjugation.
Summing the resulting discrepancy on a stable event gives exactly its
counting error. On a subgroup H it gives the degree-normalized error of
the degree-one count for M^H, using primes unramified in M.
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
open Finset

def conjugators {G : Type*} [Group G] (P : G → Prop) (x : G) :=
  Nat.card {a : G // P (a⁻¹ * x * a)}

theorem conjugators_sum {G : Type*} [Group G] [Fintype G] (P : G → Prop) (x : G) :
    ∑ g : G with P g, conjugators (· = g) x = conjugators P x := by
  simp only [conjugators,Nat.card_eq_fintype_card,Fintype.card_subtype]
  erw [sum_card_fiberwise_eq_card_filter (univ : Finset G) (univ.filter P) (fun a => a⁻¹ * x * a)]
  simp only [mem_filter,mem_univ,true_and]

theorem conjugators_stable {G : Type*} [Group G] [Fintype G]
    (P : G → Prop) (h : Stable P) (x : G) :
    conjugators P x = if P x then Nat.card G else 0 := by
  simp only [conjugators,Nat.card_eq_fintype_card,Fintype.card_subtype,h x]
  by_cases hx : P x <;> simp [hx]

variable (M : IntermediateField ℚ QB) [NumberField M] [IsGalois ℚ M]
    (t : ℝ) (P : Gal(M/ℚ) → Prop)

def mass (g : Gal(M/ℚ)) : ℝ :=
  ((∑ q ∈ unramBelow M t, (conjugators (· = g) (atPrime M q) : ℝ)) - primeMass t) /
    Nat.card Gal(M/ℚ)

theorem mass_sum :
    ∑ g : Gal(M/ℚ) with P g, mass M t g =
      ((∑ q ∈ unramBelow M t, (conjugators P (atPrime M q) : ℝ)) -
        Nat.card {g // P g} * primeMass t) / Nat.card Gal(M/ℚ) := by
  unfold mass
  rw [← sum_div,sum_sub_distrib,sum_comm,sum_const,nsmul_eq_mul]
  have he : (univ.filter P).card = Nat.card {g // P g} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp_rw [← Nat.cast_sum,conjugators_sum,he]

theorem stable_count (hs : Stable P) :
    ∑ q ∈ unramBelow M t, (conjugators P (atPrime M q) : ℝ) =
      (frobeniusBelow M P t).card * (Nat.card Gal(M/ℚ) : ℝ) := by
  simp only [conjugators_stable P hs,Nat.cast_ite,Nat.cast_zero]
  rw [←sum_filter,unramBelow,filter_filter,sum_const,nsmul_eq_mul]
  rfl

theorem stable_mass (hs : Stable P) :
    ∑ g : Gal(M/ℚ) with P g, mass M t g =
      ((frobeniusBelow M P t).card : ℝ) - primeMass t * portionOf P := by
  rw [mass_sum,stable_count M t P hs,sub_div,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    portionOf,mul_div_assoc',mul_comm _ (primeMass t)]

variable (H : Subgroup Gal(M/ℚ)) [NumberField (fixed M H)]

theorem subgroup_count :
    ∑ q ∈ unramBelow M t, (conjugators (· ∈ H) (atPrime M q) : ℝ) =
      (∑ q ∈ unramBelow M t, ((degreeOne (fixed M H) q).card : ℝ)) * Nat.card H := by
  rw [sum_mul]
  apply sum_congr rfl
  intro q hq
  rw [←Nat.cast_mul]
  exact congrArg (Nat.cast (R := ℝ)) (frobenius_count M H q (mem_filter.mp hq).2)

theorem subgroup_mass :
    total (mass M t) H =
      ((∑ q ∈ unramBelow M t, ((degreeOne (fixed M H) q).card : ℝ)) - primeMass t) /
        (finrank ℚ (fixed M H) : ℝ) := by
  have he : Nat.card Gal(M/ℚ) = finrank ℚ (fixed M H) * Nat.card H :=
    by rw [IsGalois.card_aut_eq_finrank,fixed_degree]
  rw [total,mass_sum,subgroup_count M t H,he,Nat.cast_mul]
  rw [show Nat.card {g : Gal(M/ℚ) // g ∈ H} = Nat.card H from rfl,mul_comm _ (primeMass t),
    ← sub_mul,mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.conjugators_sum
#print axioms ECPoints.Exclusion.PrimeIdeals.conjugators_stable
#print axioms ECPoints.Exclusion.PrimeIdeals.mass_sum
#print axioms ECPoints.Exclusion.PrimeIdeals.stable_count
#print axioms ECPoints.Exclusion.PrimeIdeals.stable_mass
#print axioms ECPoints.Exclusion.PrimeIdeals.subgroup_count
#print axioms ECPoints.Exclusion.PrimeIdeals.subgroup_mass
