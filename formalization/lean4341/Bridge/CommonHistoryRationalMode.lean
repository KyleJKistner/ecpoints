import Bridge.CommonHistoryFourier
import Bridge.CommonHistoryGenerator
import Bridge.NorthDensity

/-!
# An arbitrary marked mode from rational conjugacy events in one absolute field
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.FrobeniusAverage
open Finset
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic


open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record

open ECPoints.Global.NorthBridge (Frob)

open ECPoints.Exclusion.PrimeIdeals

variable (p : Nat.Primes) (n : ℕ) {C : Type*} [Group C] [Fintype C]
    (H : Subgroup GQ) (ν : GQ →* (ZMod (p.val^(n+1)))ˣ)
    (rep : (ZMod (p.val^(n+1)))ˣ → GQ) (ψ : H →* C)
    (ker : ∀ g, g ∈ H ↔ ν g = 1)
    (sec : ∀ u, ν (rep u) = u)
    (full : Function.Surjective ψ)
    (K : IntermediateField ℚ QB) [NumberField K] [IsGalois ℚ K]
    (sub : K.fixingSubgroup ≤ H)
    (avoid : Finset Nat.Primes) (hun : ∀ q ∉ avoid, Unram K q)
    {a b e₁ e₂ : ℝ} (hab : a ≤ b)
    (h₁ : ∀ R : Gal(K/ℚ) → Prop, Stable R → Generators R → PrimeError K R a e₁)
    (h₂ : ∀ R : Gal(K/ℚ) → Prop, Stable R → Generators R → PrimeError K R b e₂)

include ker sec full sub hun hab h₁ h₂ in
theorem rational_mode (f : C → ℂ)
    (conj : ∀ x y : H, f (ψ (y⁻¹*x*y)) = f (ψ x))
    (inv : ∀ x y : H, x.val⁻¹*y.val ∈ K.fixingSubgroup → f (ψ x) = f (ψ y))
    (cov : Covariant p n H ν ψ f K.fixingSubgroup)
    (bound : ∀ x, ‖f x‖ ≤ 1) :
    ‖∑ i ∈ window a b avoid, marked H rep ψ f (Frob i) -
      ((primeMass b - primeMass a:ℝ):ℂ) * mean f‖ ≤
      (Nat.card (ZMod (p.val^(n+1)))ˣ:ℝ) * (2*(e₁+e₂) + avoid.card) := by
  let ρ : GQ →* Gal(K/ℚ) := AlgEquiv.restrictNormalHom K
  have onto : Function.Surjective ρ := AlgEquiv.restrictNormalHom_surjective QB
  have hk : ρ.ker = K.fixingSubgroup := K.restrictNormalHom_ker
  have hi (x y : H) (h : ρ x.val = ρ y.val) : f (ψ x) = f (ψ y) := by
    apply inv
    rw [← hk,MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]
  obtain ⟨F,hF,hB,hm,agree⟩ := induce H ν rep ρ ψ f ker sec onto full conj hi
    (hk.le.trans sub) bound
  rw [← hk] at cov
  have gen := marked_generators p n H ν rep ρ ψ f ker sec onto (hk.le.trans sub) cov F agree
  have h := rational_window K F hF gen (Nat.cast_nonneg _) hB avoid hun hab h₁ h₂
  have hw (q : Nat.Primes) : F (atPrime K q) = marked H rep ψ f (Frob q) := agree _
  simpa only [hm,hw] using h

#print axioms rational_mode

end ECPoints.Conductor.HaarFinite.FrobeniusAverage
