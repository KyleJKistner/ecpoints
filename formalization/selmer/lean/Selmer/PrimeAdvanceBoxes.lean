import Selmer.PrimeAdvanceCount

/-!
# Retained tuples counted inside the original marked conductor family

A draw comes with a rational-prime support and one local choice per
prime. If the marked conductor determines the draw, all discarded
samples have zero mass. The outside weights are now computed, and
the required marginal divisor bound is a conclusion.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Conductors
open Finset Support Boxes
open scoped Classical

variable {P : Finset ℕ} {N : ℕ} {good : ℕ → Prop} {C H : ℚ} {W : ℕ}
  {Ω : Type*} {s : Ω → Finset ℕ} (M : ℕ → Type*) [∀ p, Fintype (M p)]

def marks (p : ℕ) := Fintype.card (M p)

/-- The outside factors are included in the code. Positions may depend
on outside data. There is no lower bound on the number of tuples retained. -/
structure Encoding (P : Finset ℕ) (N : ℕ) (s : Ω → Finset ℕ) where
  valid : ∀ x, s x ∈ supports P N
  localMark : ∀ x, ∀ p ∈ s x, M p
  faithful : ∀ x y, s x = s y →
    (∀ p (hx : p ∈ s x) (hy : p ∈ s y), localMark x p hx = localMark y p hy) → x = y

variable {M}

namespace Encoding
variable (E : Encoding M P N s) [Fintype Ω]

include E in
/-- First count by support, then by the independent local choices in
the full family. No product law for the retained subset is needed. -/
theorem count_by_support (A : Finset (Finset ℕ)) :
    Fintype.card {x // s x ∈ A} ≤ ∑ t ∈ A, wt (marks M) t := by
  let R := fun t : A => ∀ p : t.val, M p.val
  let f : {x // s x ∈ A} → Σ t : A, R t := fun x =>
    ⟨⟨s x.val,x.property⟩,fun p => E.localMark x.val p.val p.property⟩
  have hcard : Fintype.card (Σ t : A, R t) = ∑ t ∈ A, wt (marks M) t := by
    rw [Fintype.card_sigma]
    conv_rhs => rw [← Finset.sum_coe_sort]
    apply Fintype.sum_congr
    intro t
    dsimp only [R]
    rw [Fintype.card_pi,wt]
    conv_rhs => rw [← Finset.prod_coe_sort]
    rfl
  rw [← hcard]
  apply Fintype.card_le_of_injective f
  intro x y h
  refine Subtype.ext (E.faithful _ _ (congrArg (fun z : Σ t : A, R t => z.1.val) h) ?_)
  intro p hx hy
  have hh : ∀ z z' : Σ t : A, R t, z = z' →
      ∀ (h₁ : p ∈ z.1.val) (h₂ : p ∈ z'.1.val), z.2 ⟨p,h₁⟩ = z'.2 ⟨p,h₂⟩ := by
    rintro z _ rfl _ _
    rfl
  exact hh (f x) (f y) h hx hy

include E in
theorem divisor_count (pool : Admissible good P) {a : Finset ℕ} (ha : Admissible good a) :
    Fintype.card {x // rad a ∣ rad (s x)} ≤ through (marks M) P N a := by
  apply le_trans _ (E.count_by_support ((supports P N).filter (a ⊆ ·)))
  apply Fintype.card_subtype_mono
  intro x hx
  exact mem_filter.mpr ⟨E.valid x, (divides_iff ha
    (pool.subset (mem_supports.mp (E.valid x)).1)).mp hx⟩

include E in
theorem marginal (pool : Admissible good P)
    (growth : Growth (marks M) P N C H) (hC : 0 ≤ C)
    (few : ∀ p, Prime p → good p → marks M p ≤ W)
    (pos : 0 < count (marks M) P N) (μ : Ω → ℚ)
    (cost : ∀ x, μ x = 1 / count (marks M) P N) :
    Marginal good C W μ (fun x => rad (s x)) := by
  apply marginal_of_local_weights (marks M) hC few
  intro a ha
  have he : mass μ (fun x => rad a ∣ rad (s x)) =
      (Fintype.card {x // rad a ∣ rad (s x)} : ℚ) / count (marks M) P N := by
    simp only [mass,cost,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
      Fintype.card_subtype,← mul_div_assoc,mul_one]
  rw [he,div_le_div_iff₀ (Nat.cast_pos.mpr pos) (Nat.cast_pos.mpr ha.pos)]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (E.divisor_count pool ha))
    (Nat.cast_nonneg _)).trans
  rw [mul_right_comm C]
  exact growth.divisor ha.pos

end Encoding

section Retained

variable {D : Type*} {I : D → Type*} {X L : (d : D) → I d → Type*}
  [∀ d, Fintype (I d)] [∀ d, DecidableEq (I d)] [∀ d i, Fintype (X d i)]

/-- A box has as many atoms as there are tuples of marked positions. -/
def outsideMass (Z : ℕ) (X : (d : D) → I d → Type*) [∀ d i, Fintype (X d i)] (d : D) : ℚ :=
  Fintype.card (∀ i, X d i) / (Z : ℚ)

theorem atom (Z : ℕ) (x : Draw X) :
    original (outsideMass Z X) X x = 1 / (Z : ℚ) := by
  letI : Nonempty (∀ i, X x.1 i) := ⟨x.2⟩
  rw [original, outsideMass,div_right_comm,div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

variable [Fintype D]
  (outside : D → Finset ℕ) (q : ∀ d i, X d i → ℕ)
  (E : Encoding M P N (fun x : Draw X => primes outside q x univ))

include E in
theorem original_marginal (pool : Admissible good P)
    (growth : Growth (marks M) P N C H) (hC : 0 ≤ C)
    (few : ∀ p, Prime p → good p → marks M p ≤ W)
    (pos : 0 < count (marks M) P N) :
    Marginal good C W (original (outsideMass (count (marks M) P N) X) X) (conductor outside q) :=
  E.marginal pool growth hC few pos _ (atom _)

variable [∀ d i, DecidableEq (L d i)] [∀ d i, Fintype (L d i)]
  (v : ∀ d i, X d i → L d i)
  {U J : Type*}

include E in
/-- All histories of both copies are charged together, with only a
summatory estimate for the original marked conductor family. -/
theorem exceptional_pairs (pool : Admissible good P)
    (growth : Growth (marks M) P N C H) (hC : 0 ≤ C) (hW : 0 < W)
    (few : ∀ p, Prime p → good p → marks M p ≤ W)
    (pos : 0 < count (marks M) P N)
    (F : BadFields U good) {Y : ℕ} (hY : edge F.D F.start ≤ Y)
    (S : J → (z : Pair v) → Finset (I z.1)) :
    mass (paired (outsideMass (count (marks M) P N) X) v)
      (F.exceptional (fun j z => seen v outside q z (S j z)) Y) ^ (4 * F.D) * Y ≤
      (32 * F.K * (budget C W * F.B)) ^ (4 * F.D) :=
  Boxes.exceptional _ v outside q
    (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (original_marginal outside q E pool growth hC few pos) F hC hW hY S

end Retained
end Selmer.Conductors

#print axioms Selmer.Conductors.Encoding.count_by_support
#print axioms Selmer.Conductors.Encoding.divisor_count
#print axioms Selmer.Conductors.original_marginal
#print axioms Selmer.Conductors.exceptional_pairs
