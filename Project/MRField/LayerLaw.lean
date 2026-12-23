import MRField.TraceFilter
import MRField.FilteredLaw
import MRField.LayerRange

/-! # Exact coupling of each kind of eligible slot with a finite Galois test -/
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
variable {b : Kind ℕ} {cut : Bool} {ζ : M}
local notation "old" => exclude s.S t ∅

variable [Fintype Γ] [Fintype D]
  [Fintype (Opening (kind s byOrder) s.S U i j b)]
  [Nonempty (Opening (kind s byOrder) s.S U i j b)]

theorem layer_law (w : layer s h' n b cut) [hg : (GKrel K M).Normal]
    (hm : M ≤ L) (hn : 1 < n) (hd : n ∣ m) (hζ : IsPrimitiveRoot ζ n) (d : n ∣ N)
    (hu : 0 < U) (hs : ∀ v ∈ s.S, (v.resPrime.val : ℝ) ≤ U)
    (ho : Other s.S t U X i j)
    (hπ : Function.Surjective π) (he : (f.comp π).ker = GKrel K L)
    (hexp : ∀ x : overImage h' π, x ^ N = 1)
    (hc : Avoid M (exclude s.S t ∅)) {δ : ℝ}
    (near : Near (traceOf (overMap h' π) hc :
      Trials M (overImage h' π) N (exclude s.S t ∅) U i j → _) δ) :
    Nonempty (SampleLaw π f δ (fun x : Opening (kind s byOrder) s.S U i j b =>
      primeElement x.val.1)) := by
  let _ := incAlg h'
  have := galoisRel h'
  have := s.gal
  let _ : Fintype (Available s h' n U i j) := @Fintype.ofFinite _ (finite_level h' n hu hs ho)
  have safe := safe_level s h' hm hd t
  have covers : ∀ v ∈ s.S, v.resPrime ∈ exclude s.S t ∅ := fun v hv => Sites.reserve _ hv
  have free := old_free (n := n) h' hu hs ho
  have mass := mass_slot (G := overImage h' π) hζ hn hd d safe hu (level_iff h') covers free
  refine Slice.condition (overImage h' π) (w.equiv hu i j) (includes_kernel h' hm hπ he)
    (B := filterSet D cut) (g := tracePoint h' π hc) mass ?_
    (trace_exact h' π hc) near ?_
  · intro z
    exact trace_filter h h' π f hc (avoid_over s t) he hexp cut z
  intro z
  exact trace_prime h' π hc z.val

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.layer_law
