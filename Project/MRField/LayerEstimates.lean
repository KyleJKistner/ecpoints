import MRField.LayerBudget
import MRField.EveryBase

/-! # One eventual estimate for the full split field and every cyclotomic divisor -/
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
variable {B : ℕ}

def enoughOrders (s : Setup h m) (a U X : ℝ) (i B : ℕ) : Prop :=
  ∀ n : ℕ, 2 < n → n ∣ m →
    ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (_ : K ≤ M),
      M ≤ L ∧ (GKrel K M).Normal ∧ GKrel K M = fixes n ({1} : Finset Kˣ) ∧
      sufficient s M a U X i B ∧ ∃ ζ : M, IsPrimitiveRoot ζ n

structure Estimates (s : Setup h m) (a U X : ℝ) (i B : ℕ) : Prop where
  main : sufficient s L a U X i B
  other : enoughOrders s a U X i B
  big : 1 ≤ i

end Auxiliary

namespace Sampling.Series
open Auxiliary Finset Sites Primes.Cells
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {m : ℕ} [NeZero m] {s : Setup h m} {E : Character k → Prop} {a b ε : ℝ} {J : ℕ}
  {A : Type} {c : Atom (Arch.number k) m → A}
  (T : Series s c E a b J ε)

theorem all_orders (hall : T.everyBase) (B : ℕ) :
    ∀ᶠ u in atTop, Estimates s a (T.cutoff u) (T.height u) (T.index u) B := by
  have hc := allowance_ge s B a
  have ho (n : ℕ) : ∀ᶠ u in atTop, 2 < n → n ∣ m →
      ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (_ : Arch.number k ≤ M),
        M ≤ L ∧ (GKrel (Arch.number k) M).Normal ∧
        GKrel (Arch.number k) M = fixes n ({1} : Finset (Arch.number k)ˣ) ∧
        Auxiliary.sufficient s M a (T.cutoff u) (T.height u) (T.index u) B ∧
        ∃ ζ : M, IsPrimitiveRoot ζ n := by
    by_cases good : 2 < n ∧ n ∣ m
    · have : NeZero n := ⟨by omega⟩
      obtain ⟨M,hM,hm,hl,hg,he,ζ,hζ⟩ := cyclo_layer s good.2
      have := Auxiliary.complex hζ good.1
      filter_upwards [hall M (period m B) _ hc] with u hu _ _
      exact ⟨M,hM,hm,hl,hg,he,hu,ζ,hζ⟩
    exact Eventually.of_forall fun _ h hd => (good ⟨h,hd⟩).elim
  filter_upwards [T.estimates (period m B) _ hc,T.long.eventually (eventually_ge_atTop 1),
    (eventually_all_finset (Iic m)).mpr (fun n _ => ho n)] with u hu hi hh
  exact ⟨hu,fun n hn hd => hh n (mem_Iic.mpr (Nat.le_of_dvd (NeZero.pos m) hd)) hn hd,hi⟩

end Sampling.Series
end MRField
#print axioms MRField.Sampling.Series.all_orders
