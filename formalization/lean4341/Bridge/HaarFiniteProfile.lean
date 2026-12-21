import Bridge.Statement

/-!
# The actual local profile is fixed by silent switches

The active set only uses inertia at good places of positive residual
width. After identifying that set it suffices to compare full local
characters on the original active and bad places. These criteria are
valid for every order of the projected character.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement
open scoped Classical

variable {E : WeierstrassCurve ℚ} {p : Nat.Primes} {k : ℕ}

abbrev ProfileChar (p : Nat.Primes) (k : ℕ) :=
  GQ →* Multiplicative (ZMod (p.val ^ (k + 1)))

/-- Equality of dependent local data after the active sets agree. -/
theorem localProfile_ext {A B : LocalProfile E p k} (ha : A.active = B.active)
    (hc : ∀ q h₁ h₂, A.chars q h₁ = B.chars q h₂) : A = B := by
  cases A with
  | mk a f =>
    cases B with
    | mk b g =>
      change a = b at ha
      subst b
      have hf : f = g := by
        funext q h
        exact hc q h h
      rw [hf]

theorem ramified_iff_of_inertia {q : Nat.Primes} {χ ψ : ProfileChar p k}
    (h : ∀ g ∈ inertia q, χ (loc q g) = ψ (loc q g)) :
    IsRamifiedAt q χ ↔ IsRamifiedAt q ψ := by
  exact ⟨fun ⟨g, hg, hn⟩ => ⟨g, hg, fun he => hn ((h g hg).trans he)⟩,
    fun ⟨g, hg, hn⟩ => ⟨g, hg, fun he => hn ((h g hg).symm.trans he)⟩⟩

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- Only the original active places occur in the full-character hypothesis. -/
theorem profileOf_eq_of_restrictions {χ ψ : ProfileChar p k}
    (hi : ∀ q, ¬IsBadPrime E p q → 0 < localWidth E p q →
      ∀ g ∈ inertia q, χ (loc q g) = ψ (loc q g))
    (hl : ∀ q, q ∈ (profileOf E p k ψ).active ∨ IsBadPrime E p q →
      ∀ g, χ (loc q g) = ψ (loc q g)) :
    profileOf E p k χ = profileOf E p k ψ := by
  apply localProfile_ext
  · ext q
    constructor
    · rintro ⟨hg, hr, hw⟩
      exact ⟨hg, (ramified_iff_of_inertia (q := q) (χ := χ) (ψ := ψ) (hi q hg hw)).mp hr,
        hw⟩
    · rintro ⟨hg, hr, hw⟩
      exact ⟨hg, (ramified_iff_of_inertia (q := q) (χ := χ) (ψ := ψ) (hi q hg hw)).mpr hr,
        hw⟩
  · intro q _ hq
    exact MonoidHom.ext (hl q hq)

/-- A change of inertia confined to width-zero primes is invisible to
the active set. -/
theorem profileOf_eq_of_width_zero {χ ψ : ProfileChar p k} {U : Set Nat.Primes}
    (hu : ∀ q ∈ U, localWidth E p q = 0)
    (hi : ∀ q ∉ U, ∀ g ∈ inertia q, χ (loc q g) = ψ (loc q g))
    (hl : ∀ q, q ∈ (profileOf E p k ψ).active ∨ IsBadPrime E p q →
      ∀ g, χ (loc q g) = ψ (loc q g)) :
    profileOf E p k χ = profileOf E p k ψ :=
  profileOf_eq_of_restrictions E
    (fun q _ hw => hi q (fun hq => hw.ne' (hu q hq))) hl

/-- Multiply the baseline by arbitrary powers of characters ramified only
at width-zero primes and locally trivial on the retained places. -/
theorem profileOf_mul_switches {I : Type*} [Fintype I] (χ : ProfileChar p k)
    (δ : I → ProfileChar p k) (e : I → ℕ)
    (hr : ∀ i q, IsRamifiedAt q (δ i) → localWidth E p q = 0)
    (hl : ∀ i q, q ∈ (profileOf E p k χ).active ∨ IsBadPrime E p q →
      localChar q (δ i) = 1) :
    profileOf E p k (χ * ∏ i, (δ i) ^ (e i)) = profileOf E p k χ := by
  have he (q : Nat.Primes) (g : GLoc q) (h : ∀ i, δ i (loc q g) = 1) :
      (χ * ∏ i, (δ i) ^ (e i)) (loc q g) = χ (loc q g) := by
    simp only [MonoidHom.mul_apply, MonoidHom.finsetProd_apply, MonoidHom.pow_apply,
      h, one_pow, Finset.prod_const_one, mul_one]
  apply profileOf_eq_of_restrictions E
  · intro q _ hw g hg
    apply he
    intro i
    by_contra hn
    exact hw.ne' (hr i q ⟨g, hg, hn⟩)
  · intro q hq g
    exact he q g fun i => DFunLike.congr_fun (hl i q hq) g

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.localProfile_ext
#print axioms ECPoints.Conductor.HaarFinite.profileOf_eq_of_restrictions
#print axioms ECPoints.Conductor.HaarFinite.profileOf_eq_of_width_zero
#print axioms ECPoints.Conductor.HaarFinite.profileOf_mul_switches
