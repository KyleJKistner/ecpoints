import MRField.TracePoint
import MRField.LayerChoices

/-! # The nonsplit restriction depends only on the fixed-field image -/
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

def filterSet (D : Type) [Group D] (cut : Bool) : Set D :=
  {d | cut = true → d ≠ 1}

theorem rotate_identity [Fintype D] (b : (ZMod N)ˣ) (d : D) (hd : d^N = 1) :
    d ^ b.val.val = 1 ↔ d = 1 := by
  refine ⟨fun he => ?_,fun he => by simp [he]⟩
  have h := rotate_mul d hd b b⁻¹
  rw [mul_inv_cancel,rotate_one _ hd] at h
  rw [← h]
  change (d ^ b.val.val) ^ _ = _
  rw [he,one_pow]

variable (h : K ≤ L) [hr : (GKrel K L).Normal] (h' : K ≤ M)
    (π : GK K →* Γ) (f : Γ →* D) (hc : Avoid M R)
local notation "T" => Trials M (overImage h' π) N R U i j

theorem trace_filter [Fintype D] (ha : Avoid L R)
    (he : (f.comp π).ker = GKrel K L) (hexp : ∀ x : overImage h' π, x ^ N = 1)
    (cut : Bool) (z : T) :
    excludeSplit h cut (z.2.1.val.comap (inc h')) ↔
      f (traceOf (overMap h' π) hc z).val ∈ filterSet D cut := by
  let g := globalFrob (hc _ (mem_segment.mp z.1.prop).2.2) z.2.1
  let u := z.2.2.1⁻¹ * overMap h' π g * z.2.2.1
  let a := f.comp (overImage h' π).subtype
  have pow : (a u)^N = 1 := by rw [← map_pow,hexp,map_one]
  have h₀ : f (traceOf (overMap h' π) hc z).val = 1 ↔
      aboveOne (inc h) (z.2.1.val.comap (inc h')) := by
    change a (u ^ z.2.2.2.val.val) = 1 ↔ _
    rw [map_pow,rotate_identity _ _ pow,
      descend_split h h' (hc _ (mem_segment.mp z.1.prop).2.2) _ (ha _ (mem_segment.mp z.1.prop).2.2),
      ← he,MonoidHom.mem_ker]
    change a _ = 1 ↔ a (overMap h' π g) = 1
    unfold u
    rw [map_mul,map_mul,map_inv,mul_assoc,inv_mul_eq_one,eq_comm,mul_eq_right]
  simp only [excludeSplit,filterSet,Set.mem_setOf_eq,ne_eq,h₀]

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.trace_filter
