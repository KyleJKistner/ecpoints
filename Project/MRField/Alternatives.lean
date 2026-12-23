import MRField.RepeatedPlace

/-!
# Arbitrary finite lists of options, conditional on the old readings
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


variable {α : I → (Arch.number k)ˣ} {D τ : ℝ}

abbrev Choice (s : Setup h n) (c : Atom (Arch.number k) n → A) (U : ℝ) (i j : ℕ)
    (α : I → (Arch.number k)ˣ) (y : GroupOf I n) :=
  {w : New s c U i j // atSlot n α w = y}

def fail {y : GroupOf I n} (l : ℕ) (z : Fin l → Choice s c U i j α y) : Prop :=
  ¬ Function.Injective fun a => (z a).val.val.1

theorem distinct (hn : 1 < n) (ht : Stock s a D U i) (hd : 0 < D)
    (z : e.Vector) (hj : Sum.inr (j,none) ∈ e.T)
    [Fintype (New s c U i j)] (d : I ↪ e.T) (ho : ∀ u, d u ≠ e.entry hj)
    (ha : ∀ u, Pole s.S (e.places z d u) (α u)) (y : GroupOf I n) (l : ℕ) :
    Uniform.prob (fail (s := s) (c := c) (U := U) (i := i) (j := j)
      (α := α) (y := y) l) ≤ (l:ℝ)^2 * (n / D^i) := by
  let f : Choice s c U i j α y → Atom (Arch.number k) n := fun w => w.val.val
  have hf : Function.Injective f :=
    fun _ _ e => Subtype.ext (Subtype.ext e)
  have hr := Uniform.collision (Fin l) f hf
    (fun w => s.fixed.regular.tame _ w.val.prop.2)
    (pow_pos hd i) (e.stock_point hn ht z hj d ho ha y)
  rw [Fintype.card_fin] at hr
  exact hr

def NoCollisions (l : ℕ) (τ : ℝ) :=
  ∀ (j : ℕ) (z : e.Vector) (hj : Sum.inr (j,none) ∈ e.T)
    [Fintype (New s c U i j)] (I : Type) [Fintype I] (d : I ↪ e.T),
    (∀ u, d u ≠ e.entry hj) → ∀ (α : I → (Arch.number k)ˣ),
    (∀ u, Pole s.S (e.places z d u) (α u)) → ∀ y : GroupOf I n,
    Uniform.prob (fail (s := s) (c := c) (U := U) (i := i) (j := j)
      (α := α) (y := y) l) < τ

end Experiment

theorem Series.distinct (T : Series s c E a b J ε) (hn : 1 < n)
    (l : ℕ) {τ : ℝ} (ht : 0 < τ) :
    ∀ᶠ d in atTop, (T.trial d).NoCollisions l τ := by
  have he : Tendsto (fun d => (l:ℝ)^2 * (n / (2:ℝ)^(T.index d))) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (((inverse_decay.comp T.long).const_mul (n:ℝ)).const_mul ((l:ℝ)^2))
  filter_upwards [T.stock one_lt_two.le,he.eventually (gt_mem_nhds ht)] with d h₁ h₂
  intro j z hj _ I _ f ho α ha y
  exact ((T.trial d).distinct hn h₁ (by norm_num) z hj f ho ha y l).trans_lt h₂

end Sampling
end MRField
#print axioms MRField.Sampling.Series.distinct
