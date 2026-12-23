import MRField.RelativeFrob
import MRField.PointedSlot

/-! # Realize the finite quotient readings by powers of actual Frobenius elements -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical
namespace Auxiliary
open Local Place Finset IntermediateField Frobenius Ray Primes
variable {K M L : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [NumberField L]
  {n m : ℕ} [NeZero n] [NeZero m] {r : Nat.Primes}
open Primes.Cells Sites Euler Ray Symbols
variable {h : K ≤ L} {h' : K ≤ M} {s : Setup h m}
  {U X a : ℝ} {i j J : ℕ} {I : Type} [Fintype I] {t : I → FinPlace K}
open Prime.PIT CyclicTests
variable {Γ D : Type} [Group Γ] [Group D] {π : GK K →* Γ} {f : Γ →* D}
  {N : ℕ} [NeZero N] {R : Finset Nat.Primes}

abbrev overImage (h' : K ≤ M) (π : GK K →* Γ) := (π.comp (descend h')).range

abbrev overMap (h' : K ≤ M) (π : GK K →* Γ) := (π.comp (descend h')).rangeRestrict

theorem includes_kernel (h' : K ≤ M) (hm : M ≤ L)
    (hπ : Function.Surjective π) (he : (f.comp π).ker = GKrel K L) :
    f.ker ≤ overImage h' π := by
  intro g hg
  obtain ⟨g,rfl⟩ := hπ g
  have h₀ : g ∈ GKrel K L := he ▸ (show g ∈ (f.comp π).ker from hg)
  exact ⟨⟨g.val,GK_antitone hm h₀⟩,rfl⟩

variable (h' : K ≤ M) (π : GK K →* Γ) (hc : Avoid M R)
local notation "T" => Trials M (overImage h' π) N R U i j

def tracePoint (z : T) : GK K :=
  let σ := Function.surjInv (π.comp (descend h')).rangeRestrict_surjective z.2.2.1
  let g := globalFrob (hc _ (mem_segment.mp z.1.prop).2.2) z.2.1
  descend h' ((σ⁻¹ * g * σ)^z.2.2.2.val.val)

theorem trace_exact (z : T) :
    (traceOf (overMap h' π) hc z).val = π (tracePoint h' π hc z) := by
  let q := π.comp (descend h')
  let σ := Function.surjInv q.rangeRestrict_surjective z.2.2.1
  let g := globalFrob (hc _ (mem_segment.mp z.1.prop).2.2) z.2.1
  change ((z.2.2.1⁻¹ * q.rangeRestrict g * z.2.2.1)^z.2.2.2.val.val :
      q.range).val = q ((σ⁻¹ * g * σ)^z.2.2.2.val.val)
  have he : q.rangeRestrict σ = z.2.2.1 := Function.surjInv_eq _ _
  change _ = (q.rangeRestrict ((σ⁻¹ * g * σ)^z.2.2.2.val.val)).val
  rw [map_pow,map_mul,map_mul,map_inv,he]

theorem trace_prime (z : T) :
    primeElement (z.2.1.val.comap (inc h')) (tracePoint h' π hc z) :=
  descend_prime h' _ z.2.1 _ _

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.includes_kernel
#print axioms MRField.Auxiliary.trace_exact
#print axioms MRField.Auxiliary.trace_prime
