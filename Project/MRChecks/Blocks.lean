import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Actual blocks in a permutation of the directions

An order assigns to each direction its position, starting at zero. Scores
are monotone functions of sets of directions. We prove the inclusions
after the block swap, the existence of three equal colors, and the
separation of adjacent pairs of steps, including for a geometric schedule.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Blocks

variable {k : ℕ}
abbrev Order (k : ℕ) := Equiv.Perm (Fin k)

def front (w : Order k) (j : ℕ) := {i | (w i).val < j}

def first (w : Order k) (n : ℕ) := front w (n/8)
def second (w : Order k) (n : ℕ) :=
  {i | n/8 ≤ (w i).val ∧ (w i).val < 2*(n/8)}
def rest (w : Order k) (n : ℕ) :=
  {i | 2*(n/8) ≤ (w i).val ∧ (w i).val < n}

theorem included (w : Order k) (n : ℕ) :
    first w n ⊆ front w (n+2) ∧ second w n ⊆ front w (n+2) := by
  simp only [first, second, front, Set.subset_def, Set.mem_ofPred_eq]
  constructor
  · intro i hi; omega
  · intro i hi; omega

theorem disjoint_blocks (w : Order k) (n : ℕ) :
    Disjoint (first w n) (second w n) ∧
    Disjoint (first w n ∪ second w n) (rest w n) := by
  simp only [Set.disjoint_left, first, second, rest, front, Set.mem_ofPred_eq, Set.mem_union]
  constructor <;> intro i hi hj <;> omega

def flipPos (k t a : ℕ) : ℕ :=
  if 2*t ≤ k then
    if a < t then a+t else if a < 2*t then a-t else a
  else a

def switch (t : ℕ) (a : Fin k) : Fin k :=
  ⟨flipPos k t a.val,by unfold flipPos; split_ifs <;> omega⟩

theorem switch_twice (t : ℕ) : Function.Involutive (switch (k := k) t) := by
  intro a
  apply Fin.ext
  change flipPos k t (flipPos k t a.val) = a.val
  unfold flipPos
  split_ifs <;> omega

def exchange (k t : ℕ) : Order k ≃ Order k where
  toFun := fun w => w.trans (switch_twice t).toPerm
  invFun := fun w => w.trans (switch_twice t).toPerm
  left_inv := by intro w; ext i; exact congrArg Fin.val (switch_twice t (w i))
  right_inv := by intro w; ext i; exact congrArg Fin.val (switch_twice t (w i))

theorem to_next (w : Order k) {n m : ℕ} (next : n+2 ≤ m/8) (fits : m+2 ≤ k) :
    front w (n+2) ⊆ first w m ∧
    front w (n+2) ⊆ second (exchange k (m/8) w) m := by
  constructor
  · intro i hi; exact lt_of_lt_of_le (show (w i).val < n+2 from hi) next
  · intro i hi
    have lt := lt_of_lt_of_le (show (w i).val < n+2 from hi) next
    change m/8 ≤ (switch (m/8) (w i)).val ∧ (switch (m/8) (w i)).val < 2*(m/8)
    simp only [switch,flipPos,ite_eq_left (by omega : 2*(m/8) ≤ k),ite_eq_left lt]
    omega

def Triple {Color : Type} (col : Fin k → Color) (w : Order k) (n : ℕ)
    (z a b : Fin k) : Prop :=
  z ∈ rest w n ∧ a ∈ rest w n ∧ b ∈ rest w n ∧
  z ≠ a ∧ z ≠ b ∧ a ≠ b ∧ col z = col a ∧ col z = col b

theorem three {Color : Type} [Fintype Color] (col : Fin k → Color) (w : Order k)
    (n : ℕ) (fits : n+2 ≤ k) (many : Fintype.card Color * 2 < n-2*(n/8)) :
    ∃ z a b, Triple col w n z a b := by
  classical
  let e : Fin (n-2*(n/8)) → Fin k := fun i => w.symm ⟨2*(n/8)+i.val,by omega⟩
  have he : Function.Injective e := by
    intro i j h
    have t := congrArg Fin.val (w.symm.injective h)
    exact Fin.ext (Nat.add_left_cancel t)
  have pos (i) : e i ∈ rest w n := by
    simp only [e, rest, Set.mem_ofPred, Equiv.apply_symm_apply]
    omega
  obtain ⟨c,hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (col ∘ e)
    (n := 2) (by simpa using many)
  obtain ⟨i,j,l,hi,hj,hl,hij,hil,hjl⟩ := Finset.two_lt_card_iff.mp hc
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply] at hi hj hl
  exact ⟨e i,e j,e l,pos i,pos j,pos l,he.ne hij,he.ne hil,he.ne hjl,
    hi.trans hj.symm,hi.trans hl.symm⟩

structure Schedule (k M colors : ℕ) where
  n : ℕ → ℕ
  fits : ∀ i < M, n i + 2 ≤ k
  gap : ∀ i j, i < j → j < M → n i + 2 ≤ n j / 8
  many : ∀ i < M, colors * 2 < n i - 2*(n i/8)

variable {M colors : ℕ}

theorem distinct (S : Schedule k M colors) (place : ℕ → ℕ)
    (ran : ∀ i < M, S.n i ≤ place i ∧ place i ≤ S.n i + 1) :
    Set.InjOn place ↑(Finset.range M) ∧ ∀ i < M, place i < k := by
  constructor
  · intro i hi j hj eq
    have a := Finset.mem_range.mp hi
    have b := Finset.mem_range.mp hj
    have u := ran i a
    have v := ran j b
    rcases lt_trichotomy i j with h|h|h
    · have := S.gap i j h b; omega
    · exact h
    · have := S.gap j i h a; omega
  · intro i hi
    have := S.fits i hi
    have := ran i hi
    omega

def geometric (M colors start : ℕ) (big : 8*(colors+2) < start) :
    Schedule (start*16^M + 2) M colors where
  n := fun i => start * 16^i
  fits := by
    intro i hi
    exact Nat.add_le_add_right (Nat.mul_le_mul_left start
      (Nat.pow_le_pow_right (by decide) hi.le)) 2
  gap := by
    intro i j hij _
    have lo : start ≤ start * 16^i := Nat.le_mul_of_pos_right start (by positivity)
    have h : start * 16^(i+1) ≤ start * 16^j := Nat.mul_le_mul_left start (Nat.pow_le_pow_right (by decide) hij)
    rw [pow_succ,← mul_assoc] at h
    omega
  many := by
    intro i _
    have hi : start ≤ start * 16^i := Nat.le_mul_of_pos_right start (by positivity)
    omega

end MRChecks.Blocks
#print axioms MRChecks.Blocks.three
#print axioms MRChecks.Blocks.geometric
