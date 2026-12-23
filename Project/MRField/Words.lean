import MRField.Tails

/-!
# Marked squarefree supports

A word specifies one nontrivial local character at each prime in
its finite support. We also count choices satisfying a predicate that
can depend on the prime and on the character.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MRField.Euler
open Finset Real Filter
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {A c H X : ℝ}

abbrev Word (L : V → Type) := Σ s : Finset V, (v : s) → L v.val

variable {L : V → Type} [∀ v, Fintype (L v)]

def words (q : V → ℝ) (L : V → Type) [∀ v, Fintype (L v)] (D : Finset V) (X : ℝ) :
    Finset (Word L) := (window q D X).sigma (fun _ => univ)

@[simp] theorem mem_words {x : Word L} : x ∈ words q L D X ↔ x.1 ∈ window q D X := by
  simp [words]

def size (s : Finset (Word L)) : ℝ := s.card

theorem sum_words (q : V → ℝ) (D : Finset V) (X : ℝ) (f : ∀ v, L v → ℝ) :
    (∑ x ∈ words q L D X, ∏ v : x.1, f v (x.2 v)) =
    mass q (fun v => ∑ a, f v a) D X := by
  rw [words,sum_sigma,mass]
  apply sum_congr rfl
  intro s hs
  rw [val,← prod_coe_sort]
  exact (Fintype.prod_sum (fun v : s => f v.val)).symm

theorem count_exact (q : V → ℝ) (D : Finset V) (X : ℝ)
    (h : ∀ v ∈ D, w v = Fintype.card (L v)) :
    size (words q L D X) = mass q w D X := by
  have e := sum_words q D X (L := L) (fun _ _ => 1)
  simp only [prod_const_one,sum_const,card_univ,nsmul_eq_mul,mul_one] at e
  rw [size,e]
  exact sum_congr rfl fun s hs => prod_congr rfl fun v hv =>
    (h v ((mem_window.mp hs).1 hv)).symm

theorem word_event (q : V → ℝ) (D : Finset V) (X : ℝ)
    (h : ∀ v ∈ D, w v = Fintype.card (L v)) (P : Finset V → Prop) :
    size ((words q L D X).filter (fun x => P x.1)) = event q w D X P := by
  have he : (words q L D X).filter (fun x => P x.1) =
      ((window q D X).filter P).sigma (fun s => (univ : Finset ((v : s) → L v.val))) := by
    ext x
    simp
  rw [size,he,card_sigma,Nat.cast_sum,event]
  apply sum_congr rfl
  intro s hs
  rw [card_univ,Fintype.card_pi,Nat.cast_prod,val]
  conv_rhs => rw [← prod_coe_sort]
  exact prod_congr rfl fun (v : s) _ => (h v.val ((mem_window.mp (mem_filter.mp hs).1).1 v.property)).symm

def number (P : ∀ v, L v → Prop) (x : Word L) : ℝ :=
  ∑ v : x.1, if P v (x.2 v) then (1:ℝ) else 0

def marked (P : ∀ v, L v → Prop) (v : V) : ℝ :=
  (univ.filter (P v)).card

def price (P : ∀ v, L v → Prop) (v : V) (a : L v) : ℝ :=
  if P v a then exp (-1) else 1

theorem price_sum (P : ∀ v, L v → Prop) (v : V) :
    ∑ a, price P v a = (Fintype.card (L v) - marked P v) + exp (-1)*marked P v := by
  have e (a : L v) :
      price P v a = 1 + (exp (-1) - 1) * (if P v a then 1 else 0) := by
    unfold price
    split <;> ring
  simp only [e,sum_add_distrib,← mul_sum,← sum_filter,sum_const,card_univ,nsmul_eq_mul,mul_one]
  unfold marked
  ring

omit [∀ v, Fintype (L v)] in
theorem price_prod (P : ∀ v, L v → Prop) (x : Word L) :
    (∏ v : x.1, price P v (x.2 v)) = exp (-number P x) := by
  rw [number,← sum_neg_distrib,exp_sum]
  apply prod_congr rfl
  intro v hv
  simp only [price]
  split <;> simp

theorem fewer (P : ∀ v, L v → Prop) (h : ∀ v ∈ D, w v = Fintype.card (L v))
    (q : V → ℝ) (X r : ℝ) :
    size ((words q L D X).filter fun x => number P x < r) ≤
      exp r * mass q (reduce w (marked P)) D X := by
  have e : mass q (reduce w (marked P)) D X = ∑ x ∈ words q L D X, exp (-number P x) := by
    simp_rw [← price_prod, sum_words]
    exact sum_congr rfl fun s hs => prod_congr rfl fun v hv => by
      rw [reduce,h v ((mem_window.mp hs).1 hv)]
      exact (price_sum P v).symm
  rw [e,mul_sum,size,← sum_boole]
  apply sum_le_sum
  intro x hx
  rw [← exp_add]
  split
  · rename_i he
    exact one_le_exp_iff.mpr (by linarith)
  exact (exp_pos _).le

end MRField.Euler
#print axioms MRField.Euler.fewer
