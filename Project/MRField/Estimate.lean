import MRField.IntervalLaw
import MRField.Intervals

/-!
# The uniform short-interval estimate used at a single size
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Frobenius
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Prime.PIT Local IntermediateField Finset
open scoped Classical
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {p : Nat.Primes} {G : Type} [Group G]

variable {M : IntermediateField ℚ ℂ} [NumberField M] {q : GK K →* G}
open Real NumberField OAI.NumberTheory.RankCircuits.PNT ZetaPrime

open CyclicTests
variable [Fintype G] {R : Finset Nat.Primes} {n : ℕ} [NeZero n] {C t u : ℝ}

open Euler

def gate (B : Finset G) (f : G → ℝ) (g : G) : ℝ := if g ∈ B then f g else 0

def Estimate (K : IntermediateField ℚ ℂ) [NumberField K]
    (n : ℕ) [NeZero n] (H W : ℝ) (J i : ℕ) :=
  ∀ (Y : ℝ), edge H (i/J) ≤ Y →
    ∀ (G : Type) [Group G] [Fintype G] (q : GK K →* G),
    IsLocallyConstant q → Function.Surjective q → (∀ g : G, g^n = 1) →
    (Fintype.card G:ℝ) ≤ W^i →
    ∀ (M : IntermediateField ℚ ℂ) [NumberField M], Corresponds q ⊥ M →
      ∀ (R : Finset Nat.Primes), Avoid M R → primeCost R ≤ W^i → (R.card:ℝ) ≤ W^i →
      ∀ (B : Finset G), B.Nonempty → ∀ (f : G → ℝ), (∀ g, 0 ≤ f g ∧ f g ≤ 1) →
      let Z := sample q n (gate B (fun _ => 1)) R Y (width i)
      width i * Y * B.card / 2 ≤ log Y * Z ∧ 0 < Z ∧
      |sample q n (gate B f) R Y (width i) / Z - (∑ g ∈ B, f g) / B.card| ≤ 8*width i

end MRField.Frobenius
