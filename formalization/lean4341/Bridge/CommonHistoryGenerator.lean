import Bridge.CommonHistoryRationalWindow
import Bridge.CommonHistoryInduce

/-!
# Power-compatible induction of a marked prime test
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


open ECPoints.Exclusion.PrimeIdeals

variable {G L C : Type*} [Group G] [Group L] [Group C]
    (p : Nat.Primes) (n : ℕ)
    (H : Subgroup G) (ν : G →* (ZMod (p.val ^ (n+1)))ˣ)
    (rep : (ZMod (p.val ^ (n+1)))ˣ → G) (ρ : G →* L)
    (ψ : H →* C) (f : C → ℂ)
    (ker : ∀ g, g ∈ H ↔ ν g = 1)
    (sec : ∀ u, ν (rep u) = u)
    (onto : Function.Surjective ρ) (sub : ρ.ker ≤ H)
local notation "N" => p.val ^ (n+1)

/-- A power of the test element and a change of the mark must be
made together.  Reversibility is needed only in the absolute quotient. -/
def Covariant (J : Subgroup G) : Prop :=
  ∀ (x y : H) (δ : G) (a b : ℕ), (ν δ).val = (a : ZMod N) →
    y.val = δ⁻¹ * (x.val ^ a) * δ →
    x.val⁻¹ * (x.val ^ a) ^ b ∈ J → f (ψ y) = f (ψ x)

include ker in
theorem mem_conj (g τ : G) : τ⁻¹*g*τ ∈ H ↔ g ∈ H := by
  rw [ker,ker,map_mul,map_mul,map_inv,mul_right_comm,inv_mul_cancel,one_mul]

include ker sub in
theorem extend_power
    (cov : Covariant p n H ν ψ f ρ.ker)
    (x δ : G) (a b : ℕ) (hδ : (ν δ).val = (a : ZMod N))
    (back : (ρ x ^ a) ^ b = ρ x) :
    extend H ψ f (δ⁻¹ * (x ^ a) * δ) = extend H ψ f x := by
  have hrev : x⁻¹ * (x ^ a) ^ b ∈ ρ.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_pow,map_pow,back,inv_mul_cancel]
  by_cases hx : x ∈ H
  · let u : H := ⟨x,hx⟩
    let v : H := ⟨δ⁻¹ * (x ^ a) * δ,(mem_conj p n H ν ker _ _).mpr (H.pow_mem hx _)⟩
    change extend H ψ f v.val = extend H ψ f u.val
    rw [extend_val,extend_val]
    exact cov u v δ a b hδ rfl hrev
  rw [extend_zero H ψ f hx]
  apply extend_zero
  rw [mem_conj p n H ν ker]
  intro h
  exact hx (H.inv_mem_iff.mp ((H.mul_mem_cancel_right (H.pow_mem h b)).mp (sub hrev)))

variable [Finite L]

include ker sec onto sub in
theorem marked_generators
    (cov : Covariant p n H ν ψ f ρ.ker)
    (F : L → ℂ) (agree : ∀ g, F (ρ g) = marked H rep ψ f g)
    (x y : L) (e : Subgroup.zpowers x = Subgroup.zpowers y) :
    F x = F y := by
  obtain ⟨g,rfl⟩ := onto x
  obtain ⟨b,hb,_⟩ := powers_of_generators e.symm
  obtain ⟨a,ha,rfl⟩ := prime_power_lift p e
  rw [← map_pow,agree,agree]
  have cop : a.Coprime N := (p.property.coprime_iff_not_dvd.mpr ha).symm.pow_right _
  let m : (ZMod N)ˣ := ZMod.unitOfCoprime a cop
  apply Fintype.sum_equiv (Equiv.mulRight m)
  intro u
  let r := rep u
  let s := rep (u*m)
  have changeMark : (ν (r⁻¹*s)).val = (a : ZMod N) := by
    rw [map_mul,map_inv,show ν r = u from sec _,show ν s = u*m from sec _,
      inv_mul_cancel_left]
    rfl
  have he : (ρ (r⁻¹*g*r) ^ a) ^ b = ρ (r⁻¹*g*r) := by
    rw [map_mul,map_mul,map_inv]
    simpa only [MulAut.conj_apply,inv_inv,map_pow] using
      congrArg (MulAut.conj ((ρ r)⁻¹)) hb
  have e' := extend_power p n H ν ρ ψ f ker sub cov (r⁻¹*g*r) (r⁻¹*s) a b changeMark he
  have eq : (r⁻¹*s)⁻¹ * (r⁻¹*g*r)^a * (r⁻¹*s) = s⁻¹ * g^a * s := by
    have h : (r⁻¹*g*r)^a = r⁻¹*g^a*r := by
      simpa only [MulAut.conj_apply,inv_inv] using (map_pow (MulAut.conj r⁻¹) g a).symm
    rw [h]
    group
  rw [eq] at e'
  exact e'.symm

#print axioms marked_generators

end ECPoints.Conductor.HaarFinite.FrobeniusAverage
