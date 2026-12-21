import Selmer.Selection
import Selmer.Exposure

/-!
# Intervals of marked primes
Y is the set before the width and evaluation cuts. Its labels are the
chosen Frobenius representatives (compatible lifts at omitted primes).
The endpoint prime counts may include more primes than Y. Every marked
prime is counted once, including distinct marks above the same prime.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Marked
open scoped Classical
open Fintype Sampling Selection Selection.Model

variable {G M A B Y Z : Type*} {p k : ℕ}
variable [Fintype Y] [Fintype G]

def push (n : ℚ) (g : Y → G) (live : Y → Prop) (s : G) : ℚ :=
  atom (fun y => if live y then 1/n else 0) g s

omit [Fintype G] in
theorem dominated {n : ℚ} (hn : 0 < n) (g : Y → G) (live : Y → Prop) :
    ∀ s, 0 ≤ push n g live s ∧ push n g live s ≤ push n g (fun _ => True) s := by
  intro s
  unfold push atom
  constructor
  · apply Finset.sum_nonneg
    intro y _
    dsimp only
    split_ifs <;> first | exact le_rfl | exact (one_div_pos.mpr hn).le
  · apply Finset.sum_le_sum
    intro y _
    simp only [if_true]
    split_ifs <;> first | exact le_rfl | exact (one_div_pos.mpr hn).le

theorem integrate (n : ℚ) (g : Y → G) (live : Y → Prop) (f : G → ℚ) :
    mass (push n g live) f = (∑ y, if live y then f (g y) else 0) / n := by
  unfold mass push
  rw [← grouped (fun y => if live y then 1/n else 0) g f]
  simp only [mass, Finset.sum_mul, ite_mul, zero_mul, one_div, div_eq_mul_inv, ite_mul]
  apply Fintype.sum_congr
  intro y
  split <;> ring

/-- The input on an atom can be stated using unnormalized integer counts. -/
theorem raw_count {n : ℚ} (hn : 0 < n) (g : Y → G) (live : Y → Prop)
    (q : G → A) (c : A) :
    n * atom (push n g live) q c =
      (card {y // live y ∧ q (g y) = c} : ℚ) := by
  have eq : atom (push n g live) q c =
      mass (push n g live) (fun s => if q s = c then 1 else 0) := by
    simp [mass, atom, mul_ite]
  rw [eq, integrate, mul_div_cancel₀ _ hn.ne']
  simp [← ite_and, ← Finset.sum_filter, card_subtype]


variable [Group G] [Group M] [Fintype B] [DecidableEq B] [NeZero p]
    (L : Model G M A B p k) (g : Y → G) (live : Y → Prop)

abbrev Cell (a : Vec B p k) (W : A → Prop) := {y // L.condition a W (g y)}

def value (f : A → ℚ) (y : Y) := if live y then f (L.cl (L.r (g y))) else 0

theorem formula (n : ℚ) (a : Vec B p k) (W : A → Prop) (f : A → ℚ) :
    L.tests.sumOn (push n g live) a W f =
      (∑ y : Cell L g a W, value L g live f y.val) / n := by
  unfold Tests.sumOn
  rw [integrate]
  have h : (∑ y, if L.condition a W (g y) then value L g live f y else 0) =
      ∑ y : Cell L g a W, value L g live f y.val := by
    rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun y => L.condition a W (g y))
      (fun y => by simp)]
  rw [← h]
  apply congrArg (fun x => x / n)
  apply Fintype.sum_congr
  intro y
  have hκ : (L.κ (g y)).toAdd = a ↔ L.κ (g y) = Multiplicative.ofAdd a :=
    ⟨fun he => congrArg Multiplicative.ofAdd he, fun he => congrArg Multiplicative.toAdd he⟩
  simp only [tests, probes, Tests.draw, restrict, condition, hκ, value]
  split_ifs <;> first | rfl | tauto

theorem den_count (n : ℚ) (a : Vec B p k) (W : A → Prop) :
    L.den (push n g (fun _ => True)) a W = (card (Cell L g a W) : ℚ)/n := by
  rw [den, formula]
  simp [value]

theorem cell_mean {n : ℚ} (hn : 0 < n) (a : Vec B p k) (W : A → Prop) (f : A → ℚ) :
    L.frac (push n g live) (push n g (fun _ => True)) a W f =
      Exposure.uniform (fun y : Cell L g a W => value L g live f y.val) := by
  rw [frac, formula, den_count, div_div_div_cancel_right₀]
  all_goals first | exact hn.ne' | rfl


/-- Endpoint counts and deleted primes, before any conditioning.
The denominator restores inactive points with compatible lifts. -/
def Counts (I : Interval) : Prop :=
  (card {y // ¬live y} : ℚ) ≤ I.loss ∧
  ∀ u c, ∃ hi lo : ℕ,
    |(hi : ℚ) - I.hi * atom (uniform G) (L.tests.q u) c| ≤ I.upper ∧
    |(lo : ℚ) - I.lo * atom (uniform G) (L.tests.q u) c| ≤ I.lower ∧
    let n := (card {y // live y ∧ L.tests.q u (g y) = c} : ℚ)
    n ≤ (hi : ℚ) - lo ∧ (hi : ℚ) - lo ≤ n + I.loss

omit [Fintype G] [Group G] [Group M] [Fintype B] [NeZero p] [DecidableEq B] in
theorem restore (live t P : Y → Prop) (sub : ∀ y, live y → t y) :
    (card {y // live y ∧ P y} : ℚ) ≤ card {y // t y ∧ P y} ∧
    (card {y // t y ∧ P y} : ℚ) ≤ (card {y // live y ∧ P y} : ℚ) + card {y // ¬ live y} := by
  constructor
  · exact Nat.cast_le.mpr (Fintype.card_subtype_mono _ _ (fun y hy => ⟨sub y hy.1, hy.2⟩))
  · rw [← Nat.cast_add, Nat.cast_le, card_subtype, card_subtype, card_subtype]
    apply le_trans _ (Finset.card_union_le _ _)
    refine Finset.card_le_card fun y hy => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at *
    exact or_iff_not_imp_left.mpr (fun h h' => h ⟨h', hy.2⟩)


theorem to_raw {I : Interval} (data : Counts L g live I)
    (t : Y → Prop) (sub : ∀ y, live y → t y) :
    L.Raw I (push (I.hi-I.lo) g t) := by
  intro u c
  obtain ⟨x,y,hx,hy,hl,hu⟩ := data.2 u c
  refine ⟨I.grows, x, y, hx, hy, ?_⟩
  rw [raw_count (sub_pos.mpr I.grows)]
  have hh := restore live t (fun z => L.tests.q u (g z) = c) sub
  have hh' : (card {y // live y ∧ L.tests.q u (g y) = c} : ℚ) ≤
      card {y // t y ∧ L.tests.q u (g y) = c} ∧
      (card {y // t y ∧ L.tests.q u (g y) = c} : ℚ) ≤
      (card {y // live y ∧ L.tests.q u (g y) = c} : ℚ) + card {y // ¬ live y} := by
    convert hh using 2 <;> congr 4 <;> exact Subsingleton.elim _ _
  have h0 : |(card {y // t y ∧ L.tests.q u (g y) = c} : ℚ) - ((x : ℚ) - y)| ≤ I.loss := by
    rw [abs_le]
    constructor <;> linarith only [hl, hu, hh'.1, hh'.2, data.1]
  convert h0 using 4; congr 2; exact Subsingleton.elim _ _

end Selmer.Marked
#print axioms Selmer.Marked.to_raw
#print axioms Selmer.Marked.cell_mean

