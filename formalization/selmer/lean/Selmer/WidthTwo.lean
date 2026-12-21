import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
open Module Fintype
open scoped Classical

/-!
# The exact width-two transition

Columns record the images of the vectors of a basis indexed by ι.
All finite expectations are over the rationals. The input for the
geometric calculation is a two-dimensional totally isotropic relaxed
image in determinant coordinates. Arithmetic duality, the realization
of the graphs by local characters and prime equidistribution are external.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.WidthTwo
variable {k ι : Type*} [Field k]

/-- Dimension of the span of the columns of the localization matrix. -/
def rk (A : ι → k × k) := finrank k (Submodule.span k (Set.range A))

theorem plane_dim (k : Type*) [Field k] : finrank k (k × k) = 2 := by
  rw [Module.finrank_prod, Module.finrank_self]

theorem rk_le (A : ι → k × k) : rk A ≤ 2 :=
  (Submodule.finrank_le (Submodule.span k (Set.range A))).trans_eq (plane_dim k)

theorem rk_zero (A : ι → k × k) : rk A = 0 ↔ A = 0 := by
  rw [rk, Submodule.finrank_eq_zero, Submodule.span_eq_bot]
  constructor
  · exact fun h => funext fun i => h (A i) ⟨i, rfl⟩
  · rintro rfl x ⟨i,rfl⟩
    rfl

private def dir : Option k → k × k
  | none => (0,1)
  | some c => (1,c)

private lemma dir_ne (c : Option k) : dir c ≠ 0 := by
  cases c <;> simp [dir,Prod.ext_iff]

private lemma normalize_dir (z : k × k) : ∃ c : Option k, ∃ a : k, a • dir c = z := by
  by_cases h : z.1 = 0
  · exact ⟨none, z.2, by simp [dir, Prod.ext_iff, h]⟩
  · exact ⟨some (z.2 / z.1), z.1, by simp [dir, Prod.ext_iff, h, mul_div_cancel₀]⟩

private lemma unique_dir {a b : k} {c d : Option k} (ha : a ≠ 0)
    (eq : a • dir c = b • dir d) : c = d := by
  cases c <;> cases d <;> simp [dir,Prod.ext_iff] at eq ⊢
  · simp [← eq.1,ha] at eq
  · exact (ha eq.1).elim
  · exact mul_left_cancel₀ ha (eq.2.trans (by rw [eq.1]))

private def rowCol (z : Option k × {v : ι → k // v ≠ 0}) (i : ι) :=
  z.2.val i • dir z.1

private lemma rowCol_one (z : Option k × {v : ι → k // v ≠ 0}) : rk (rowCol z) = 1 := by
  have le : Submodule.span k (Set.range (rowCol z)) ≤ Submodule.span k {dir z.1} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨z.2.val i,rfl⟩
  have h1 : rk (rowCol z) ≤ 1 :=
    (Submodule.finrank_mono le).trans_eq (finrank_span_singleton (dir_ne z.1))
  have h0 : rk (rowCol z) ≠ 0 := by
    intro h
    apply z.2.property
    funext i
    exact (smul_eq_zero.mp (show z.2.val i • dir z.1 = 0 from
      congrFun ((rk_zero _).mp h) i)).resolve_right (dir_ne z.1)
  omega

/-- A nonzero column fixes a unique projective direction. The remaining
data are a nonzero row of coefficients along that direction. -/
def rankOneEquiv : (Option k × {v : ι → k // v ≠ 0}) ≃ {A : ι → k × k // rk A = 1} := by
  apply Equiv.ofBijective (fun z => ⟨rowCol z, rowCol_one z⟩)
  constructor
  · rintro ⟨c,v⟩ ⟨d,w⟩ e
    have eq (i : ι) : v.val i • dir c = w.val i • dir d :=
      congrFun (congrArg Subtype.val e) i
    obtain ⟨i,hi⟩ : ∃ i, v.val i ≠ 0 := by
      by_contra! h
      exact v.property (funext h)
    obtain rfl := unique_dir hi (eq i)
    exact Prod.ext rfl (Subtype.ext (funext fun j => smul_left_injective k (dir_ne c) (eq j)))
  · rintro ⟨A,hA⟩
    let S := Submodule.span k (Set.range A)
    let x : ι → S := fun i => ⟨A i, Submodule.subset_span ⟨i,rfl⟩⟩
    obtain ⟨i,hi⟩ : ∃ i, A i ≠ 0 := by
      by_contra! h
      exact one_ne_zero (hA.symm.trans ((rk_zero A).mpr (funext h)))
    have hn : x i ≠ 0 := fun h => hi (congrArg Subtype.val h)
    have gen := (finrank_eq_one_iff_of_nonzero' (K := k) (x i) hn).mp hA
    obtain ⟨c,a,ha⟩ := normalize_dir (A i)
    let v : ι → k := fun j => (gen (x j)).choose * a
    have hv (j : ι) : v j • dir c = A j := by
      dsimp only [v]
      rw [mul_smul,ha]
      exact congrArg Subtype.val (gen (x j)).choose_spec
    have nz : v ≠ 0 := by
      intro e
      apply hi
      rw [← hv i,e,Pi.zero_apply,zero_smul]
    exact ⟨⟨c,v,nz⟩,Subtype.ext (funext hv)⟩

section Counts
variable (k ι : Type*) [Field k] [Fintype k] [Fintype ι]

theorem count_zero : card {A : ι → k × k // rk A = 0} = 1 := by
  simp only [rk_zero,card_subtype_eq]

theorem count_one : card {A : ι → k × k // rk A = 1} = (card k + 1) * (card k ^ card ι - 1) := by
  rw [← card_congr rankOneEquiv, card_prod, card_option, card_subtype_compl (· = 0),
    card_subtype_eq, card_fun]

omit [Field k] in
theorem count_all : card (ι → k × k) = (card k ^ card ι)^2 := by
  rw [card_fun,card_prod,mul_pow,sq]


private theorem sum_event {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (x : ℚ) :
    (∑ a, if p a then x else 0) = card {a // p a} * x := by
  rw [card_subtype, ← Finset.sum_filter]
  simp

/-- Rank enumeration against an arbitrary rational test. The final
coefficient vanishes also for the empty and single-column matrices. -/
theorem sum_by_rank (f : ℕ → ℚ) :
    (∑ A : ι → k × k, f (rk A)) =
      f 0 + ((card k : ℚ) + 1) * ((card k : ℚ) ^ card ι - 1) * f 1 +
        ((card k : ℚ) ^ card ι - 1) * ((card k : ℚ) ^ card ι - card k) * f 2 := by
  have e (A : ι → k × k) :
      f (rk A) = f 2 + (if rk A = 0 then f 0 - f 2 else 0) +
          (if rk A = 1 then f 1 - f 2 else 0) := by
    have h := rk_le A
    rcases (show rk A = 0 ∨ rk A = 1 ∨ rk A = 2 by omega) with h|h|h <;> simp [h]
  have one : 1 ≤ card k ^ card ι := one_le_pow₀ (card_pos (α := k))
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_event, sum_event,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, count_all, count_zero, count_one,
    Nat.cast_mul, Nat.cast_sub one]
  push_cast
  ring

theorem count_two : (card {A : ι → k × k // rk A = 2} : ℚ) =
    ((card k : ℚ) ^ card ι - 1) * ((card k : ℚ) ^ card ι - card k) := by
  have h := sum_by_rank k ι (fun r => if r = 2 then 1 else 0)
  rw [sum_event] at h
  simpa using h

end Counts

/-- The width-one walk on test functions. The down coefficient at zero
vanishes, so the truncated subtraction has no effect. -/
def P (q : ℚ) (f : ℕ → ℚ) (h : ℕ) : ℚ :=
  1 / q^h * f (h+1) + (1 - 1 / q^h) * f (h-1)

def up (q : ℚ) (h : ℕ) : ℚ := 1 / q^(2*h+1)

def down (q : ℚ) (h : ℕ) : ℚ := (1 - 1 / q^h) * (1 - q / q^h)

theorem down_small (q : ℚ) (hq : q ≠ 0) (h : ℕ) (hh : h ≤ 1) : down q h = 0 := by
  rcases (show h = 0 ∨ h = 1 by omega) with rfl|rfl <;> simp [down,hq]

theorem P_square (q : ℚ) (hq : q ≠ 0) (f : ℕ → ℚ) (h : ℕ) :
    P q (P q f) h = up q h * f (h+2) + down q h * f (h-2) +
      (1 - up q h - down q h) * f h := by
  cases h with
  | zero => simp [P,up,down]
  | succ n =>
    have sub : n+1-2 = n-1 := by omega
    simp only [P, up, down, Nat.succ_eq_add_one, Nat.add_sub_cancel, sub,
      pow_succ, pow_mul']
    have hn := pow_ne_zero n hq
    generalize q ^ n = a at *
    field_simp
    ring

/-- Prediction from the old rank and a graph match. -/
def nextHeight (h u : ℕ) (c b : k) : ℕ :=
  if u = 2 then h-2 else if u = 0 ∧ c = b then h+2 else h

/-- The label is averaged after the matrix. The matching graph may be
selected by any function of the matrix before this label is sampled. -/
theorem exact_transition [Fintype k] [Fintype ι]
    (c : (ι → k × k) → k) (f : ℕ → ℚ) :
    (∑ A : ι → k × k, ∑ b : k, f (nextHeight (card ι) (rk A) (c A) b)) /
      ((card (ι → k × k) : ℚ) * card k) =
        P (card k) (P (card k) f) (card ι) := by
  let h := card ι
  let q : ℚ := card k
  let g (r : ℕ) : ℚ := if r = 2 then q * f (h-2) else
    q * f h + (if r = 0 then f (h+2) - f h else 0)
  have label (A : ι → k × k) :
      (∑ b : k, f (nextHeight h (rk A) (c A) b)) = g (rk A) := by
    by_cases two : rk A = 2
    · simp [nextHeight,g,two,q]
    by_cases zero : rk A = 0
    · have e (b : k) : f (nextHeight h (rk A) (c A) b) =
          f h + (if c A = b then f (h+2) - f h else 0) := by
        by_cases hb : c A = b <;> simp [nextHeight,zero,hb]
      simp_rw [e]
      rw [Finset.sum_add_distrib, Fintype.sum_ite_eq]
      simp [g,q,zero]
    · simp [nextHeight,g,two,zero,q]
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr card_pos.ne'
  rw [Finset.sum_congr rfl (fun A _ => label A)]
  rw [sum_by_rank, count_all, P_square q hq]
  have hpow := pow_ne_zero h hq
  simp [g, up, down, pow_succ, pow_mul', -one_div]
  dsimp [h, q] at hpow hq ⊢
  generalize (card k : ℚ) ^ card ι = a at *
  field_simp
  ring

end Selmer.WidthTwo
#print axioms Selmer.WidthTwo.count_zero
#print axioms Selmer.WidthTwo.count_one
#print axioms Selmer.WidthTwo.count_two
#print axioms Selmer.WidthTwo.sum_by_rank
#print axioms Selmer.WidthTwo.down_small
#print axioms Selmer.WidthTwo.P_square
#print axioms Selmer.WidthTwo.exact_transition
