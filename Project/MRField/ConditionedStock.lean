import MRField.ManyOptions

/-!
# Supply of primes in an experiment after conditioning
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m n : ℕ} [hp : Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {E : Character k → Prop}

namespace Experiment
open Symbols Finset
open scoped BigOperators
variable (e : Experiment s c E x U a b i J ε) {I : Type} [Fintype I]


variable {α : I → (Arch.number k)ˣ} {D : ℝ}

def Stock (_s : Setup h n) (a D U : ℝ) (i : ℕ) : Prop :=
  letI := incAlg h
  1 ≤ i ∧ Ample U (optionCost (Arch.number k) L n a * D) i

theorem stock_many (hn : 1 < n) (ht : Stock s a D U i)
    (z : e.Vector) (hj : Sum.inr (j,none) ∈ e.T)
    [Fintype (New s c U i j)] (d : I ↪ e.T) (ho : ∀ u, d u ≠ e.entry hj)
    (ha : ∀ u, Pole s.S (e.places z d u) (α u))
    (F : Finset (GroupOf I n)) (hf : F.Nonempty) :
    D^i ≤ (Nat.card {w : New s c U i j // atSlot n α w ∈ F} : ℝ) := by
  let _ := incAlg h
  have := s.gal
  have := galoisRel h
  have hL := Auxiliary.law (c := c) hn e.scale (e.other z hj d ho) (e.length d) ha
  have hκ := coeff_bound (K := Arch.number k) (L := L) (n := n) ht.1 (e.length d)
  exact hL.many (Sites.lower (zero_lt_one.trans_le e.scale.lower) i j) ht.2 hκ F hf

theorem stock_point (hn : 1 < n) (ht : Stock s a D U i)
    (z : e.Vector) (hj : Sum.inr (j,none) ∈ e.T)
    [Fintype (New s c U i j)] (d : I ↪ e.T) (ho : ∀ u, d u ≠ e.entry hj)
    (ha : ∀ u, Pole s.S (e.places z d u) (α u)) (y : GroupOf I n) :
    D^i ≤ (Nat.card {w : New s c U i j // atSlot n α w = y} : ℝ) := by
  simpa only [mem_singleton] using e.stock_many hn ht z hj d ho ha {y} (singleton_nonempty y)

end Experiment

theorem Series.stock (T : Series s c E a b J ε) {D : ℝ} (hd : 1 ≤ D) :
    ∀ᶠ d in atTop, Experiment.Stock s a D (T.cutoff d) (T.index d) := by
  let _ := incAlg h
  have hu : 1 ≤ optionCost (Arch.number k) L n a * D :=
    one_le_mul_of_one_le_of_one_le cost_ge hd
  exact (T.long.eventually (eventually_ge_atTop 1)).and (T.ample _ hu)

end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.stock_point
#print axioms MRField.Sampling.Series.stock
