import Bridge.PowerReplacementRationalLift

/-!
# Two- and three-field prime-ideal criteria

An orbit of subgroup differences uses two fields. Its complement
away from the common intersection, inside a fixed subgroup U, uses
three. No input on the other conjugate fields is required.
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
open Finset

def AtFixed (H : Subgroup Gal(M/ℚ)) (t ε : ℝ) : Prop :=
  let _ := fixed_number M H
  IdealError (fixed M H) t ε

variable {ι : Type*} [Finite ι] {H : Subgroup Gal(M/ℚ)}
    {F : ι → Subgroup Gal(M/ℚ)} (o : Orbit H F) (i : ι)
    (R : Gal(M/ℚ) → Prop) (stable : Stable R)

include hp hx hs ht

theorem fixed_bound (J : Subgroup Gal(M/ℚ)) (h : AtFixed M J t ε) :
    |total (mass M t) J| ≤ ε + (B₀) := by
  let _ := fixed_number M J
  exact subgroup_bound M S hp hx hs ht J h

include o stable in
theorem star_error (test : ∀ g, R g ↔ star H F g)
    (h₀ : AtFixed M H t ε) (h₁ : AtFixed M (F i) t ε) :
    PrimeError M R t (2 * Nat.card ι * (ε + (B₀))) := by
  rw [PrimeError,←stable_mass M t R stable,
    show R = star H F from funext fun g => propext (test g),
    star_total _ (mass_invariant M) o i,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have hb := (abs_sub _ _).trans (add_le_add (fixed_bound M S hp hx hs ht _ h₁)
    (fixed_bound M S hp hx hs ht _ h₀))
  refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans ?_
  exact le_of_eq (by ring)

include o stable in
theorem three_error (U : Subgroup Gal(M/ℚ)) (le : ∀ j, F j ≤ U)
    (test : ∀ g, R g ↔ (g ∈ U ∧ g ∉ H) ∧ ¬ star H F g)
    (h₀ : AtFixed M H t ε) (h₁ : AtFixed M (F i) t ε) (h₂ : AtFixed M U t ε) :
    PrimeError M R t (2 * Nat.card ι * (ε + (B₀))) := by
  have e : ∑ g : Gal(M/ℚ) with R g, mass M t g =
      ∑ g : Gal(M/ℚ) with (g ∈ U ∧ g ∉ H) ∧ ¬ star H F g, mass M t g := by
    refine sum_congr ?_ (fun _ _ => rfl)
    ext g
    simp only [mem_filter,mem_univ,true_and,test]
  rw [stable_mass M t R stable,complement_total _ (mass_invariant M) o i U le] at e
  have ho : 0 ≤ (Nat.card ι : ℝ) - 1 := by
    have : Nonempty ι := ⟨i⟩
    exact sub_nonneg.mpr (by exact_mod_cast (Nat.card_pos (α:=ι)))
  rw [PrimeError,e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Nat.card ι)),abs_mul,abs_of_nonneg ho]
  have h := add_le_add (add_le_add (fixed_bound M S hp hx hs ht _ h₂)
    (mul_le_mul_of_nonneg_left (fixed_bound M S hp hx hs ht _ h₁) (Nat.cast_nonneg (Nat.card ι))))
    (mul_le_mul_of_nonneg_left (fixed_bound M S hp hx hs ht _ h₀) ho)
  exact h.trans_eq (by ring)

include stable in
theorem quiet_error (p : Nat.Primes) (U : Subgroup Gal(M/ℚ))
    (hU : Nat.card U ∣ p.val * (p.val^2 - 1))
    (test : ∀ g, R g ↔ g ∈ U ∧ g ^ p.val ≠ 1)
    (i : Sylow p.val U)
    (h₀ : AtFixed M ⊥ t ε) (h₁ : AtFixed M (embedded p U i) t ε) (h₂ : AtFixed M U t ε) :
    PrimeError M R t (2 * ((p.val : ℝ)+1) * (ε + (B₀))) := by
  have e (g) : R g ↔ (g ∈ U ∧ g ∉ (⊥ : Subgroup Gal(M/ℚ))) ∧
      ¬ star ⊥ (embedded p U) g := by
    rw [test,embedded_star p U hU,Subgroup.mem_bot]
    constructor
    · rintro ⟨hu,hn⟩
      exact ⟨⟨hu,fun h => hn (by rw [h,one_pow])⟩,fun h => hn h.2.1⟩
    · rintro ⟨⟨hu,hn⟩,h⟩
      exact ⟨hu,fun he => h ⟨hu,he,hn⟩⟩
  have le : ∀ j, embedded p U j ≤ U := fun j => Subgroup.map_subtype_le _
  have main := three_error M S hp hx hs ht (embedded_orbit p U hU) i R stable U le e h₀ h₁ h₂
  have nn := (abs_nonneg _).trans (fixed_bound M S hp hx hs ht _ h₀)
  refine main.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) nn)
  exact_mod_cast sylow_count p hU

end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.fixed_bound
#print axioms ECPoints.Exclusion.PrimeIdeals.star_error
#print axioms ECPoints.Exclusion.PrimeIdeals.three_error
#print axioms ECPoints.Exclusion.PrimeIdeals.quiet_error
