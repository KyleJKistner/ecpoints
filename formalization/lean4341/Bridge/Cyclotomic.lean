import Bridge.Involution
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.Cyclotomic.Gal

/-!
# A concrete cyclotomic coefficient ring at every prime power

Complete the cyclotomic integers at ζ − 1. Use the absolute norm
to identify the residue field. Extend the automorphism ζ ↦ ζ⁻¹
to the completion and keep the primitive root of unity.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ECPoints.Coef

open IsCyclotomicExtension NumberField Ideal AdicCompletion

section Conjugation
variable (n : ℕ) [NeZero n] (K : Type) [Field K] [CharZero K]
  [IsCyclotomicExtension {n} ℚ K]

def bar : K ≃ₐ[ℚ] K :=
  fromZetaAut (zeta_spec n ℚ K).inv (Polynomial.cyclotomic.irreducible_rat (NeZero.pos _))

theorem bar_zeta : bar n K (zeta n ℚ K) = (zeta n ℚ K)⁻¹ :=
  fromZetaAut_spec _ _

theorem bar_involution : Function.Involutive (bar n K) := by
  let e := bar n K
  have h : e.toAlgHom.comp e.toAlgHom = AlgHom.id ℚ K := by
    apply ((zeta_spec n ℚ K).powerBasis ℚ).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen]
    change bar n K (bar n K (zeta n ℚ K)) = zeta n ℚ K
    rw [bar_zeta,map_inv₀,bar_zeta,inv_inv]
  exact fun x => DFunLike.congr_fun h x

def integerBar : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv (bar n K).toRingEquiv
abbrev omega := (zeta_spec n ℚ K).toInteger
abbrev delta := omega n K - 1

theorem stable : I (delta n K) = Ideal.map (integerBar n K) (I (delta n K)) := by
  unfold I
  rw [Ideal.map_span,Set.image_singleton]
  exact Ideal.span_singleton_eq_span_singleton.mpr
    ((zeta_spec n ℚ K).toInteger_isPrimitiveRoot.associated_sub_one_map_sub_one
      (integerBar n K).toIntAlgEquiv)

theorem onIntegers : Function.Involutive (integerBar n K) := by
  intro x
  exact RingOfIntegers.ext (bar_involution n K x)

theorem unitary : omega n K * integerBar n K (omega n K) = 1 := by
  apply RingOfIntegers.ext
  change zeta n ℚ K * bar n K (zeta n ℚ K) = 1
  rw [bar_zeta,mul_inv_cancel₀ ((zeta_spec n ℚ K).ne_zero (NeZero.ne _))]

abbrev ring := J (delta n K)
abbrev into := toJ (delta n K)
abbrev root := into n K (omega n K)
abbrev involution : StarRing (ring n K) :=
  conjugation _ _ (stable n K) (onIntegers n K)

theorem unitary_root :
    letI := involution n K
    root n K * star (root n K) = 1 := by
  change into n K (omega n K) * extend _ _ (stable n K) (into n K (omega n K)) = 1
  rw [extend_of,← map_mul,unitary,map_one]

theorem uniformizer_eq : into n K (delta n K) = root n K - 1 := by
  unfold delta root
  rw [map_sub,map_one]

end Conjugation

section Ring
variable (p k : ℕ) [hp : Fact p.Prime] (K : Type) [Field K] [NumberField K]
  [IsCyclotomicExtension {p^(k+1)} ℚ K]
local notation "N" => p^(k+1)

theorem maximal : (I (delta N K)).IsMaximal :=
  (IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one p k (zeta_spec N ℚ K)).isMaximal
    (IsCyclotomicExtension.Rat.span_zeta_sub_one_ne_bot p k (zeta_spec N ℚ K))

theorem residue_size : Nat.card (𝓞 K ⧸ I (delta N K)) = p := by
  have h := IsCyclotomicExtension.Rat.absNorm_span_zeta_sub_one p k (zeta_spec N ℚ K)
  rw [Ideal.absNorm_apply,Submodule.cardQuot_apply] at h
  exact h

def residueEquiv : (𝓞 K ⧸ I (delta N K)) ≃+* ZMod p := by
  let := Nat.finite_of_card_ne_zero (show Nat.card (𝓞 K ⧸ I (delta N K)) ≠ 0 by
    rw [residue_size]; exact hp.out.ne_zero)
  letI := Fintype.ofFinite (𝓞 K ⧸ I (delta N K))
  exact (ZMod.ringEquivOfPrime _ hp.out
    (Nat.card_eq_fintype_card.symm.trans (residue_size p k K))).symm

def reduction : ring N K →+* ZMod p :=
  (residueEquiv p k K).toRingHom.comp (evalOneₐ (I (delta N K))).toRingHom

theorem primitive : IsPrimitiveRoot (root N K) N := by
  have : Nontrivial (ring N K) := (reduction p k K).domain_nontrivial
  exact (zeta_spec N ℚ K).toInteger_isPrimitiveRoot.map_of_injective
    (FaithfulSMul.algebraMap_injective (𝓞 K) (ring N K))

theorem unif : Selmer.KummerPreimage.Uniformizer (root N K - 1) := by
  let := maximal p k K
  rw [← uniformizer_eq]
  exact uniformizer _ (zeta_spec N ℚ K).zeta_sub_one_prime.ne_zero

theorem converges : Selmer.KummerPreimage.Complete (root N K - 1) := by
  rw [← uniformizer_eq]
  let := comp (delta N K)
  exact complete _

def coefficients :
    letI := involution N K
    Selmer.Cyclo.Data (ring N K) (ZMod p) N :=
  letI := involution N K
  { u := root N K
    root := (primitive p k K).pow_eq_one
    unitary := unitary_root N K
    uniformizer := unif p k K
    ρ := reduction p k K
    surj := (residueEquiv p k K).surjective.comp (evalOneₐ_surjective _)
    kernel := fun x => by
      change residueEquiv p k K (evalOneₐ _ x) = 0 ↔ _
      rw [map_eq_zero_iff _ (residueEquiv p k K).injective,← uniformizer_eq]
      exact kernel (delta N K) x }

end Ring
end ECPoints.Coef

#print axioms ECPoints.Coef.coefficients
