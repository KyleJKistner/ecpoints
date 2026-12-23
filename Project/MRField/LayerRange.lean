import MRField.LayerChoices
import MRField.PointedSlot

/-! # Auxiliary primes for each ramification order with the old sites excluded -/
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

theorem avoid_over (s : Setup h m)
    (t : I → FinPlace K) : Avoid L (exclude s.S t ∅) := by
  let _ := incAlg h
  have := s.gal
  have := galoisRel h
  exact fun r hr => (safety t s.safe s.fixed.regular.tame r hr).clear

theorem safe_level (s : Setup h m) (h' : K ≤ M) (hm : M ≤ L)
    [hg : (GKrel K M).Normal] (hd : n ∣ m) (t : I → FinPlace K) :
    ∀ r ∉ exclude s.S t ∅, Safe s.S t M n r := by
  let _ := incAlg h'
  have := galoisRel h'
  exact safety t (fun v hv => (s.safe v hv).below hm)
    (fun v hv e => s.fixed.regular.tame v hv (dvd_trans e hd))

variable [hg : (GKrel K M).Normal]

theorem old_free (h' : K ≤ M) (hu : 0 < U) (hs : ∀ v ∈ s.S, (v.resPrime.val : ℝ) ≤ U)
    (ho : Other s.S t U X i j) (x : Atom K m)
    (hx : tag (levelTag h' n) U i x = Sum.inr (j,true)) :
    good s.S x → x.1.resPrime ∉ old := by
  let _ := incAlg h'
  have := galoisRel h'
  exact fun _ => ho.free hu (by simp) hs (level_iff h') x hx

theorem finite_level (h' : K ≤ M) (n : ℕ) [NeZero n] (hu : 0 < U)
    (hs : ∀ v ∈ s.S, (v.resPrime.val : ℝ) ≤ U)
    (ho : Other s.S t U X i j) : Finite (Available s h' n U i j) := by
  let _ := incAlg h'
  have := galoisRel h'
  let e := optionEquiv hu i j (level_iff (n := n) h')
    (fun v hv => Sites.reserve (t := t) v hv)
    (old_free (n := n) h' hu hs ho)
  exact Finite.of_surjective e e.surjective

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.safe_level
#print axioms MRField.Auxiliary.finite_level
