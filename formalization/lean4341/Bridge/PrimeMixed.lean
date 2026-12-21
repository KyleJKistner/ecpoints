import Bridge.LocalRoots
import Bridge.PrimeSites
import Bridge.LocalDimension
import Selmer.ArithInvPrime

/-!
# The higher Tate characters on the rational support

The power of p may be any positive precision. We allow an arbitrary
residue ring homomorphism to match the one used by the signed frame.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4800
namespace ECPoints.Global.Prime
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open Arithmetic (Bottom supQ)
open Procyclic Selmer Selmer.Primitive ScalarRealization ArithDual
open Function Filter Topology
attribute [local instance] factInterp

variable {s : Set Nat.Primes} {p : Nat.Primes} {r : ℕ} (hp : p ∈ s)
  (e : Embeddings) (θ : ZMod (p.val ^ r) →+* ZMod p)

include hp in
theorem power_away (r : ℕ) :
    ∀ v ∉ supQ s, ¬v.resPrime.val ∣ p.val ^ r :=
  fun v hv h => Detection.away hp v hv (v.resPrime.property.dvd_of_dvd_pow h)

def powerCharacter (hp : p ∈ s) (r : ℕ) : GKS (supQ s) →* ZMod (p.val ^ r) :=
  quotientTate (supQ s) _ (power_away hp r)

theorem power_lc (r : ℕ) : LC₁ (𝓝) (powerCharacter hp r) :=
  quotientTate_lc _ _

theorem reduce_power (hr : 0 < r) (g : GKS (supQ s)) :
    θ (powerCharacter hp r g) = character hp g := by
  induction g using QuotientGroup.induction_on with
  | _ g =>
    exact Roots.reduced_character θ (dvd_pow_self p.val hr.ne') g.val

def localRoots (hr : 0 < r) (q : Nat.Primes) :
    ArithInv.LocalRoots θ ((powerCharacter hp r).comp (loc e s q))
      ((character hp).comp (loc e s q)) (𝓝) p.val (p.val ^ (r-1)) :=
  Roots.package (MonoidHom.id (GQp q)) (e q) θ _ _ injective_id (fun t ht => by
    simpa only [MonoidHom.coe_id,Set.image_id] using ht) continuous_id
    (by rw [← pow_succ,Nat.sub_add_cancel hr]) (fun _ => rfl) (fun _ => rfl)

theorem lifted_H1 (hr : 0 < r) (v : s) :
    Surjective (ArithInv.reductionH1 (θ := θ) (ω := (powerCharacter hp r).comp (loc e s v.val))
      (χ := (character hp).comp (loc e s v.val))
      (fun g => reduce_power hp θ hr (loc e s v.val g)) (𝓝)) :=
  (localRoots hp e θ hr v.val).surjective _ (localConditions e hp v).lc

theorem step : ArithInv.Step θ (p.val : ZMod (p.val ^ r)) :=
  ArithInv.Step.primePower ((Nat.irreducible_iff_nat_prime _).mpr p.property) θ
    (fun x => ⟨x.val,ZMod.natCast_zmod_val x⟩)

theorem lift_H2 (hr : 0 < r) (v : s)
    (z : cycles ((character hp).comp (loc e s v.val)) (𝓝)) :
    ∃ a : MixedTrace.cycles ((powerCharacter hp r).comp (loc e s v.val)) (𝓝),
      ∀ g h, θ (a.val g h) = z.val g h :=
  ArithInv.lift_cycle (ω := (powerCharacter hp r).comp (loc e s v.val))
    (χ := (character hp).comp (loc e s v.val)) (step θ)
    (fun g => reduce_power hp θ hr (loc e s v.val g)) mul_nhds
    (fun _ => (continuous_loc e s v.val).continuousAt (power_lc hp r _))
    (scalar_CD (localConditions e hp v) (Curve.local_cd p v.val)) z

theorem invariant_onto (v : s) (I : (localConditions e hp v).H2 →ₗ[ZMod p] ZMod p)
    (hi : Injective I) : Surjective I := by
  let E := LocalCup.coordinate (LocalCup.ofField (Curve.atPrime p v.val))
    (localConditions e hp v) (agree e hp v.val)
  have h : Surjective (I ∘ E.symm) :=
    Finite.injective_iff_surjective.mp (hi.comp E.symm.injective)
  exact fun c => by obtain ⟨x,hx⟩ := h c; exact ⟨E.symm x,hx⟩

/-- Produce a normalized higher cycle at any retained prime. -/
theorem normalizer (hr : 0 < r) (v : s)
    (I : (localConditions e hp v).H2 →ₗ[ZMod p] ZMod p) (hi : Injective I) :
    ∃ z : MixedTrace.cycles ((powerCharacter hp r).comp (loc e s v.val)) (𝓝),
      ∃ y : cycles ((character hp).comp (loc e s v.val)) (𝓝),
        (∀ g h, θ (z.val g h) = y.val g h) ∧ I ((localConditions e hp v).cls y) = 1 := by
  obtain ⟨x,hx⟩ := invariant_onto hp e v I hi 1
  obtain ⟨y,rfl⟩ := (localConditions e hp v).cls_surjective x
  obtain ⟨z,hz⟩ := lift_H2 hp e θ hr v y
  exact ⟨z,y,hz,hx⟩

end ECPoints.Global.Prime

#print axioms ECPoints.Global.Prime.localRoots
#print axioms ECPoints.Global.Prime.lifted_H1
#print axioms ECPoints.Global.Prime.normalizer
