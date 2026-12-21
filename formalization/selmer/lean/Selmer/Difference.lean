import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Ring

/-!
# Alternating differences of a rectangular array of switches

`I` indexes the rows, `H` the columns and `A` the terms of a group-basis
expansion. Two copies of the bit vector are available in each row. A choice
`η : I → Bool` selects one copy per row. The order is `Fintype.card I`.

We treat the group-basis coefficients, exponents and prescribed square-free
coefficients as data. There are no assumptions about probabilities, characters
of a Galois group, or distribution of the switches.
-/

set_option autoImplicit false

namespace Selmer.Difference

open Finset

variable {R I H A : Type*} [CommRing R]

/-- First-order expansion around one, with a genuine quadratic remainder. -/
def LinearAtOne (π x a : R) : Prop := ∃ r, x = 1 + π * (a + π * r)

lemma LinearAtOne.mul {π x y a b : R} (hx : LinearAtOne π x a) (hy : LinearAtOne π y b) :
    LinearAtOne π (x * y) (a + b) := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  exact ⟨r + s + (a + π * r) * (b + π * s), by ring⟩

lemma LinearAtOne.pow {π x a : R} (hx : LinearAtOne π x a) (n : ℕ) :
    LinearAtOne π (x ^ n) ((n : R) * a) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

lemma LinearAtOne.prod {π : R} {f a : H → R} (h : ∀ i, LinearAtOne π (f i) (a i))
    (s : Finset H) : LinearAtOne π (∏ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (h i).mul ih

/-- A bit interpreted as a scalar. -/
def bit (R : Type*) [CommRing R] (b : Bool) : R := if b then 1 else 0

/-- Two copies of each switch, with `false` the first copy. -/
abbrev Bits (I H : Type*) := I → Bool → H → Bool

def gap (R : Type*) [CommRing R] (e : Bits I H) (i : I) (h : H) : R :=
  bit R (e i false h) - bit R (e i true h)

variable [Fintype H]

/-- The specialization of one row of one group-basis term. -/
def row (π : R) (n : H → ℕ) (e : H → Bool) : R :=
  ∏ h, ((1 + π) ^ (e h).toNat) ^ n h

lemma row_linear (π : R) (n : H → ℕ) (e : H → Bool) :
    LinearAtOne π (row π n e) (∑ h, (n h : R) * bit R (e h)) := by
  apply LinearAtOne.prod
  intro h
  apply LinearAtOne.pow
  exact ⟨0, by cases e h <;> simp [bit]⟩

lemma row_difference (π : R) (n : H → ℕ) (e : Bits I H) (i : I) :
    ∃ r, row π n (e i false) - row π n (e i true) =
      π * ((∑ h, (n h : R) * gap R e i h) + π * r) := by
  obtain ⟨x, hx⟩ := row_linear π n (e i false)
  obtain ⟨y, hy⟩ := row_linear π n (e i true)
  refine ⟨x - y, ?_⟩
  simp only [hx, hy, gap, mul_sub, sum_sub_distrib]
  ring

section Alternating

variable [Fintype I] [DecidableEq I]

def sign (R : Type*) [CommRing R] (η : I → Bool) : R :=
  ∏ i, if η i then -1 else 1

def alternating (F : (I → Bool) → R) : R :=
  ∑ η, sign R η * F η

omit [DecidableEq I] in
lemma sign_eq (η : I → Bool) :
    sign R η = (-1 : R) ^ (univ.filter fun i => η i).card := by
  rw [sign, ← prod_filter, prod_const]

/-- Sum over all `2^j` choices with the signed weight. -/
theorem alternating_product (f : I → Bool → R) :
    alternating (fun η => ∏ i, f i (η i)) = ∏ i, (f i false - f i true) := by
  have h := Fintype.prod_sum (fun i b => (if b then (-1 : R) else 1) * f i b)
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, neg_one_mul,
    one_mul, prod_mul_distrib] at h
  simpa only [alternating, sign, sub_eq_add_neg, add_comm] using h.symm

/-- A common multiplier can be used to replace each factor independently,
even when that multiplier is a zero divisor. -/
lemma scaled_product (u : R) (f g : I → R) (h : ∀ i, u * f i = u * g i) :
    u * ∏ i, f i = u * ∏ i, g i := by
  induction (univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, ← mul_assoc, h, mul_assoc,
      mul_left_comm u (g i), ih, mul_left_comm]

def term (π : R) (n : I → H → ℕ) (e : Bits I H) (η : I → Bool) : R :=
  ∏ i, row π (n i) (e i (η i))

/-- The first nonzero possible term of the alternating difference of one
monomial has degree `j`. One more factor of `π` annihilates the remainder. -/
theorem term_leading {π : R} (hπ : π ^ (Fintype.card I + 1) = 0)
    (n : I → H → ℕ) (e : Bits I H) :
    alternating (term π n e) =
      π ^ Fintype.card I * ∏ i, ∑ h, (n i h : R) * gap R e i h := by
  choose r hr using fun i => row_difference π (n i) e i
  unfold term
  rw [alternating_product (fun i b => row π (n i) (e i b))]
  simp_rw [hr]
  rw [prod_mul_distrib, prod_const, card_univ]
  apply scaled_product
  intro i
  rw [mul_add, ← mul_assoc _ π, ← pow_succ, hπ, zero_mul, add_zero]

end Alternating

section Coefficients

variable [Fintype A] [Fintype I]

/-- The square-free coefficient indexed by the set `J` of positions. -/
def squareCoeff (C : A → R) (n : A → I → H → ℕ) (J : Finset (I × H)) : R :=
  ∑ a, C a * ∏ q ∈ J, (n a q.1 q.2 : R)

omit [Fintype A] [Fintype H] [Fintype I] in
lemma pow_square_zero {x : R} (hx : x * x = 0) (n : ℕ) :
    (1 + x) ^ n = 1 + (n : R) * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      _ = 1 + ((n : R) + 1) * x + n * (x * x) := by ring
      _ = _ := by rw [hx, mul_zero, add_zero]

/-- Exact evaluation in any commutative ring in which each variable squares to
zero. Products of distinct variables need not vanish. -/
theorem square_expansion (C : A → R) (n : A → I → H → ℕ) (x : I × H → R)
    (hx : ∀ q, x q * x q = 0) :
    (∑ a, C a * ∏ i, ∏ h, (1 + x (i, h)) ^ n a i h) =
      ∑ J : Finset (I × H), squareCoeff C n J * ∏ q ∈ J, x q := by
  have hexp (a : A) :
      (∏ i, ∏ h, (1 + x (i, h)) ^ n a i h) =
        ∑ J : Finset (I × H), (∏ q ∈ J, (n a q.1 q.2 : R)) * ∏ q ∈ J, x q := by
    rw [← Fintype.prod_prod_type']
    simp_rw [pow_square_zero (hx _)]
    rw [Finset.prod_one_add, powerset_univ]
    simp_rw [prod_mul_distrib]
  simp_rw [hexp, mul_sum]
  rw [sum_comm]
  simp only [squareCoeff, sum_mul, mul_assoc]

omit [Fintype I] [Fintype H] in
lemma map_squareCoeff {S : Type*} [CommRing S] (f : R →+* S)
    (C : A → R) (n : A → I → H → ℕ) (J : Finset (I × H)) :
    f (squareCoeff C n J) = squareCoeff (fun a => f (C a)) n J := by
  simp [squareCoeff, map_sum, map_prod]

variable [DecidableEq I] [DecidableEq H]

/-- A transversal is encoded by a function choosing one column per row. -/
def graph (c : I → H) : Finset (I × H) := univ.image fun i => (i, c i)

omit [Fintype H] [Fintype A] in
lemma graph_card (c : I → H) : (graph c).card = Fintype.card I := by
  rw [graph, card_image_of_injective _ (fun i j h => congrArg Prod.fst h), card_univ]

omit [Fintype H] in
lemma squareCoeff_graph (C : A → R) (n : A → I → H → ℕ) (c : I → H) :
    squareCoeff C n (graph c) = ∑ a, C a * ∏ i, (n a i (c i) : R) := by
  unfold squareCoeff graph
  apply sum_congr rfl
  intro a _
  rw [prod_image (fun _ _ _ _ h => congrArg Prod.fst h)]

end Coefficients

section Difference

variable [Fintype I] [DecidableEq I] [DecidableEq H] [Fintype A]

/-- The group-basis expansion after bit specialization, for one entry. -/
def value (π : R) (C : A → R) (n : A → I → H → ℕ) (e : Bits I H)
    (η : I → Bool) : R :=
  ∑ a, C a * term π (n a) e η

omit [DecidableEq H] in
lemma alternating_sum (C : A → R) (F : A → (I → Bool) → R) :
    alternating (fun η => ∑ a, C a * F a η) = ∑ a, C a * alternating (F a) := by
  simp only [alternating, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  exact sum_congr rfl fun η _ => mul_left_comm _ _ _

/-- Only monomials meeting every row exactly once contribute at order `j`.
This identity holds before imposing any restrictions on the coefficients. -/
theorem transversal_difference {π : R} (hπ : π ^ (Fintype.card I + 1) = 0)
    (C : A → R) (n : A → I → H → ℕ) (e : Bits I H) :
    alternating (value π C n e) =
      π ^ Fintype.card I * ∑ c : I → H,
        squareCoeff C n (graph c) * ∏ i, gap R e i (c i) := by
  unfold value
  rw [alternating_sum C (fun a => term π (n a) e)]
  simp_rw [term_leading hπ, Fintype.prod_sum, prod_mul_distrib,
    squareCoeff_graph, sum_mul, mul_sum]
  rw [sum_comm]
  simp only [mul_sum, mul_assoc, mul_left_comm, mul_comm]

/-- The required coefficients on transversals. A constant function selects
a complete column. Summing the indicators also handles the empty index type. -/
def prescribed (B : R) (c : I → H) : R :=
  ∑ h, if c = fun _ => h then B else 0

omit [Fintype A] [DecidableEq I] in
lemma prescribed_column [Nonempty I] (B : R) (h : H) :
    prescribed B (fun _ : I => h) = B := by
  have eq (k : H) : ((fun _ : I => h) = fun _ => k) ↔ h = k :=
    ⟨fun h' => congrFun h' (Classical.arbitrary I), by rintro rfl; rfl⟩
  simp [prescribed, eq]

omit [Fintype A] [DecidableEq I] in
lemma prescribed_other (B : R) (c : I → H) (hc : ∀ h, c ≠ fun _ => h) :
    prescribed B c = 0 := by
  simp [prescribed, hc]

omit [Fintype A] in
lemma column_sum (B : R) (F : (I → H) → R) :
    (∑ c, prescribed B c * F c) = ∑ h, B * F (fun _ => h) := by
  simp only [prescribed, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

omit [Fintype A] [DecidableEq I] in
lemma map_prescribed {S : Type*} [CommRing S] (f : R →+* S) (B : R) (c : I → H) :
    f (prescribed B c) = prescribed (f B) c := by
  simp [prescribed, map_sum, apply_ite f]

/-- Reduction of the coefficient ring modulo the generator. -/
def residue (π : R) : R →+* R ⧸ Ideal.span ({π} : Set R) := Ideal.Quotient.mk _

omit [Fintype A] [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H] in
lemma top_mul_eq {π x y : R} {j : ℕ} (hπ : π ^ (j + 1) = 0)
    (h : residue π x = residue π y) : π ^ j * x = π ^ j * y := by
  have hd : π ∣ x - y := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  obtain ⟨z, hz⟩ := hd
  rw [← sub_eq_zero, ← mul_sub, hz, ← mul_assoc, ← pow_succ, hπ, zero_mul]

/-- The scalar switch formula. The factors `w` include the effects of the
outside switches. Only their reductions and the transversal coefficients of the
square-free expansion modulo `π` enter the hypothesis. -/
theorem bit_difference {π : R} (hπ : π ^ (Fintype.card I + 1) = 0)
    (C w : A → R) (n : A → I → H → ℕ) (e : Bits I H) (B : R)
    (hw : ∀ a, residue π (w a) = 1)
    (hcoeff : ∀ c : I → H, squareCoeff (fun a => residue π (C a)) n (graph c) =
      prescribed (residue π B) c) :
    alternating (value π (fun a => C a * w a) n e) =
      π ^ Fintype.card I * ∑ h, B * ∏ i, gap R e i h := by
  rw [transversal_difference hπ, ← column_sum B (fun c : I → H => ∏ i, gap R e i (c i))]
  apply top_mul_eq hπ
  rw [map_sum, map_sum]
  apply sum_congr rfl
  intro c _
  simp only [map_mul, map_squareCoeff, hw, mul_one, hcoeff, map_prescribed]

end Difference

section Reduction

variable {S : Type*} [CommRing S]

omit [Fintype H] in
/-- A map to another ring induces a map on residues. -/
lemma residue_factors (f : R →+* S) (π : R) :
    ∃ g : (R ⧸ Ideal.span ({π} : Set R)) →+* S ⧸ Ideal.span ({f π} : Set S),
      ∀ x, g (residue π x) = residue (f π) (f x) := by
  refine ⟨Ideal.Quotient.lift _ ((residue (f π)).comp f) ?_, fun _ => rfl⟩
  intro x hx
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
  change residue (f π) (f (π * y)) = 0
  rw [map_mul]
  exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr (dvd_mul_right _ _)

variable [Fintype I] [DecidableEq I] [Fintype A]

lemma map_alternating (f : R →+* S) (π : R) (C : A → R) (n : A → I → H → ℕ)
    (e : Bits I H) :
    f (alternating (value π C n e)) =
      alternating (value (f π) (fun a => f (C a)) n e) := by
  simp [alternating, sign, value, term, row, map_prod, map_sum, apply_ite f]

variable [DecidableEq H]

lemma map_bit_difference (f : R →+* S) {π : R} (hπ : f π ^ (Fintype.card I + 1) = 0)
    (C w : A → R) (n : A → I → H → ℕ) (e : Bits I H) (B : R)
    (hw : ∀ a, residue π (w a) = 1)
    (hcoeff : ∀ c : I → H, squareCoeff (fun a => residue π (C a)) n (graph c) =
      prescribed (residue π B) c) :
    f (alternating (value π (fun a => C a * w a) n e)) =
      f (π ^ Fintype.card I * ∑ h, B * ∏ i, gap R e i h) := by
  obtain ⟨g, hg⟩ := residue_factors f π
  rw [map_alternating]
  simp only [map_mul, map_pow, map_sum, map_prod]
  have hgap (i : I) (h : H) : f (gap R e i h) = gap S e i h := by
    simp [gap, bit, apply_ite f]
  simp_rw [hgap]
  apply bit_difference hπ (fun a => f (C a)) (fun a => f (w a))
  · intro a
    rw [← hg, hw, map_one]
  · intro c
    have h := congrArg g (hcoeff c)
    simpa only [map_squareCoeff, map_prescribed, hg] using h

/-- Eliminate the nilpotence assumption by working modulo `π^(j+1)`. -/
theorem bit_difference_mod (π : R) (C w : A → R) (n : A → I → H → ℕ) (e : Bits I H)
    (B : R) (hw : ∀ a, residue π (w a) = 1)
    (hcoeff : ∀ c : I → H, squareCoeff (fun a => residue π (C a)) n (graph c) =
      prescribed (residue π B) c) :
    π ^ (Fintype.card I + 1) ∣
      alternating (value π (fun a => C a * w a) n e) -
      π ^ Fintype.card I * ∑ h, B * ∏ i, gap R e i h := by
  let f := residue (π ^ (Fintype.card I + 1))
  have hz : f π ^ (Fintype.card I + 1) = 0 := by
    rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl
  exact Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq.mp (map_bit_difference f hz C w n e B hw hcoeff))

end Reduction

section Matrices

variable {D : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq H]

omit [Fintype A] [Fintype H] in
lemma graph_eq (c d : I → H) : graph c = graph d ↔ c = d := by
  constructor
  · intro h
    funext i
    have hi : (i, c i) ∈ graph d := by rw [← h]; simp [graph]
    symm; simpa [graph] using hi
  · rintro rfl
    rfl

def matrixCoeff (C : A → Matrix D D R) (n : A → I → H → ℕ)
    (J : Finset (I × H)) : Matrix D D R :=
  ∑ a, (∏ q ∈ J, (n a q.1 q.2 : R)) • C a

/-- Hypothesis on the homogeneous square-free part of degree `j`: the same
coefficient `B` on each complete column, zero on every other `j`-set.
The full-column sets are distinct when `I` is nonempty. -/
def ColumnPattern (π : R) (C : A → Matrix D D R) (n : A → I → H → ℕ)
    (B : Matrix D D R) : Prop :=
  ∀ J : Finset (I × H), J.card = Fintype.card I →
    matrixCoeff (fun a => (C a).map (residue π)) n J =
      ∑ h, if J = graph (fun _ : I => h) then B.map (residue π) else 0

lemma ColumnPattern.entry {π : R} {C : A → Matrix D D R} {n : A → I → H → ℕ}
    {B : Matrix D D R} (hp : ColumnPattern π C n B) (r s : D) (c : I → H) :
    squareCoeff (fun a => residue π (C a r s)) n (graph c) =
      prescribed (residue π (B r s)) c := by
  have he := congrArg (fun M => M r s) (hp (graph c) (graph_card c))
  simpa only [matrixCoeff, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, mul_comm, graph_eq, Matrix.ite_apply, Matrix.zero_apply,
    squareCoeff, prescribed] using he

/-- Specialized matrix for one choice of row copies. -/
def matrixZ (π : R) (C : A → Matrix D D R) (w : A → R) (n : A → I → H → ℕ)
    (e : Bits I H) (η : I → Bool) : Matrix D D R :=
  ∑ a, (w a * term π (n a) e η) • C a

omit [DecidableEq H] in
lemma matrix_alternating_entry (π : R) (C : A → Matrix D D R) (w : A → R)
    (n : A → I → H → ℕ) (e : Bits I H) (r s : D) :
    (∑ η, sign R η • matrixZ π C w n e η) r s =
      alternating (value π (fun a => C a r s * w a) n e) := by
  simp only [matrixZ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    alternating, value, mul_assoc, mul_comm, mul_left_comm]

omit [Fintype A] [DecidableEq I] [DecidableEq H] in
lemma matrix_leading_entry (π : R) (B : Matrix D D R) (e : Bits I H) (r s : D) :
    (π ^ Fintype.card I • ∑ h, (∏ i, gap R e i h) • B) r s =
      π ^ Fintype.card I * ∑ h, B r s * ∏ i, gap R e i h := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- The matrix switch identity in a ring already truncated at order `j+1`. -/
theorem matrix_bit_difference {π : R} (hπ : π ^ (Fintype.card I + 1) = 0)
    (C : A → Matrix D D R) (w : A → R) (n : A → I → H → ℕ) (e : Bits I H)
    (B : Matrix D D R) (hw : ∀ a, residue π (w a) = 1) (hp : ColumnPattern π C n B) :
    (∑ η, sign R η • matrixZ π C w n e η) =
      π ^ Fintype.card I • ∑ h, (∏ i, gap R e i h) • B := by
  ext r s
  rw [matrix_alternating_entry, matrix_leading_entry]
  exact bit_difference hπ _ w n e _ hw (hp.entry r s)

/-- Equation (bitdiff-full), with the congruence expressed as divisibility
of every entry of the difference. Neither nilpotence nor invertibility of a
factorial is required. -/
theorem matrix_bit_difference_mod (π : R) (C : A → Matrix D D R) (w : A → R)
    (n : A → I → H → ℕ) (e : Bits I H) (B : Matrix D D R)
    (hw : ∀ a, residue π (w a) = 1) (hp : ColumnPattern π C n B) (r s : D) :
    π ^ (Fintype.card I + 1) ∣
      ((∑ η, sign R η • matrixZ π C w n e η) -
        π ^ Fintype.card I • ∑ h, (∏ i, gap R e i h) • B) r s := by
  rw [Matrix.sub_apply, matrix_alternating_entry, matrix_leading_entry]
  exact bit_difference_mod π _ w n e _ hw (hp.entry r s)

end Matrices

omit [Fintype H] in
/-- The outside weight condition holds for a product of arbitrary powers of
the same specialization `1 + π`, with the bits outside the array fixed. -/
lemma outside_weight {O : Type*} [Fintype O] (π : R) (n : O → ℕ) (e : O → Bool) :
    residue π (∏ q, ((1 + π) ^ (e q).toNat) ^ n q) = 1 := by
  have hz : residue π π = 0 := (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl
  simp [map_prod, hz]

section Uniqueness

/-!
The expansion above is canonical. To distinguish square-free coefficients,
test against commuting square-zero elements in all coefficient extensions.
The proof introduces one new dual number for each variable. This works
without assuming that evaluation on the original ring detects polynomials.
-/

universe u

variable {X : Type*} {K : Type u} [CommRing K]

/-- A multilinear expression that vanishes in every coefficient extension. -/
def TestsZero (s : Finset X) (C : Finset X → K) : Prop :=
  ∀ (S : Type u) [CommRing S] (f : K →+* S) (x : X → S),
    (∀ i, x i * x i = 0) → (∑ J ∈ s.powerset, f (C J) * ∏ i ∈ J, x i) = 0

lemma powerset_split [DecidableEq X] {s : Finset X} {i : X} (hi : i ∉ s)
    (F : Finset X → K) :
    ∑ J ∈ (insert i s).powerset, F J =
      (∑ J ∈ s.powerset, F J) + ∑ J ∈ s.powerset, F (insert i J) := by
  rw [powerset_insert, sum_union, sum_image]
  · intro J hJ L hL he
    have hj : i ∉ J := not_mem_mono (mem_powerset.mp hJ) hi
    have hl : i ∉ L := not_mem_mono (mem_powerset.mp hL) hi
    simpa [hj, hl] using congrArg (fun t : Finset X => t.erase i) he
  · rw [disjoint_left]
    intro J hJ hJ'
    obtain ⟨L, _, rfl⟩ := mem_image.mp hJ'
    exact hi (mem_powerset.mp hJ (mem_insert_self i L))

/-- Split a universally vanishing expression into the part independent of `i`
and the coefficient of the new square-zero variable `i`. -/
lemma TestsZero.split [DecidableEq X] {s : Finset X} {i : X} (hi : i ∉ s)
    {C : Finset X → K} (h : TestsZero (insert i s) C) :
    TestsZero s C ∧ TestsZero s (fun J => C (insert i J)) := by
  have both (S : Type u) [CommRing S] (f : K →+* S) (x : X → S)
      (hx : ∀ j, x j * x j = 0) :
      (∑ J ∈ s.powerset, f (C J) * ∏ j ∈ J, x j) = 0 ∧
        (∑ J ∈ s.powerset, f (C (insert i J)) * ∏ j ∈ J, x j) = 0 := by
    let g : S →+* DualNumber S := TrivSqZeroExt.inlHom S S
    let y (j : X) : DualNumber S := if j = i then DualNumber.eps else g (x j)
    have hy (j : X) : y j * y j = 0 := by
      by_cases hj : j = i
      · simp [y, hj]
      · simp [y, hj, ← map_mul, hx j]
    have hyJ (J : Finset X) (hJ : J ∈ s.powerset) :
        ∏ j ∈ J, y j = g (∏ j ∈ J, x j) := by
      rw [map_prod]
      refine prod_congr rfl fun j hj => if_neg ?_
      rintro rfl
      exact hi (mem_powerset.mp hJ hj)
    have h0 := h (DualNumber S) (g.comp f) y hy
    rw [powerset_split hi] at h0
    have h1 :
        ∑ J ∈ s.powerset, (g.comp f) (C J) * ∏ j ∈ J, y j =
          g (∑ J ∈ s.powerset, f (C J) * ∏ j ∈ J, x j) := by
      rw [map_sum]
      apply sum_congr rfl
      intro J hJ
      rw [hyJ J hJ, RingHom.comp_apply, map_mul]
    have h2 :
        ∑ J ∈ s.powerset, (g.comp f) (C (insert i J)) * ∏ j ∈ insert i J, y j =
          DualNumber.eps * g (∑ J ∈ s.powerset, f (C (insert i J)) * ∏ j ∈ J, x j) := by
      rw [map_sum, mul_sum]
      apply sum_congr rfl
      intro J hJ
      have hnot : i ∉ J := not_mem_mono (mem_powerset.mp hJ) hi
      have hye : y i = DualNumber.eps := if_pos rfl
      rw [prod_insert hnot, hyJ J hJ, hye, RingHom.comp_apply, map_mul, mul_left_comm]
    rw [h1, h2] at h0
    constructor
    · simpa [g, TrivSqZeroExt.fst_sum] using congrArg TrivSqZeroExt.fst h0
    · simpa [g, DualNumber.snd_mul, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum] using
        congrArg TrivSqZeroExt.snd h0
  exact ⟨fun S _ f x hx => (both S f x hx).1, fun S _ f x hx => (both S f x hx).2⟩

lemma TestsZero.coeff {s : Finset X} {C : Finset X → K} (h : TestsZero s C) :
    ∀ J ∈ s.powerset, C J = 0 := by
  classical
  induction s using Finset.induction_on generalizing C with
  | empty =>
    have h0 := h K (RingHom.id K) (fun _ => 0) (fun _ => zero_mul _)
    simpa using h0
  | @insert i s hi ih =>
    obtain ⟨h0, h1⟩ := TestsZero.split hi h
    intro J hJ
    rw [powerset_insert] at hJ
    rcases mem_union.mp hJ with hJ | hJ
    · exact ih h0 J hJ
    · obtain ⟨L, hL, rfl⟩ := mem_image.mp hJ
      exact ih h1 L hL

variable [Fintype A] [Fintype I]

/-- Any universal expansion of the specialized polynomial in square-free
monomials has exactly the coefficients `squareCoeff`. -/
theorem squareCoeff_unique (C : A → K) (n : A → I → H → ℕ)
    (D : Finset (I × H) → K)
    (hexp : ∀ (S : Type u) [CommRing S] (f : K →+* S) (x : I × H → S),
      (∀ q, x q * x q = 0) →
      (∑ a, f (C a) * ∏ i, ∏ h, (1 + x (i, h)) ^ n a i h) =
        ∑ J : Finset (I × H), f (D J) * ∏ q ∈ J, x q) :
    D = squareCoeff C n := by
  have hz : TestsZero univ (fun J => D J - squareCoeff C n J) := by
    intro S _ f x hx
    simp only [powerset_univ, map_sub, map_squareCoeff, sub_mul, sum_sub_distrib,
      sub_eq_zero]
    rw [← hexp S f x hx, square_expansion _ _ x hx]
  funext J
  exact sub_eq_zero.mp (hz.coeff J (by simp))

/-- Truncated version of uniqueness. Test on square-zero variables whose
monomials above degree `j` vanish. Every coefficient through degree `j`
is determined. -/
theorem truncated_unique [Fintype X] [DecidableEq X] (j : ℕ) (C D : Finset X → K)
    (htest : ∀ (S : Type u) [CommRing S] (f : K →+* S) (x : X → S),
      (∀ i, x i * x i = 0) → (∀ T : Finset X, j < T.card → (∏ i ∈ T, x i) = 0) →
      (∑ T : Finset X, f (C T) * ∏ i ∈ T, x i) =
        ∑ T : Finset X, f (D T) * ∏ i ∈ T, x i)
    (J : Finset X) (hJ : J.card ≤ j) : C J = D J := by
  have hz : TestsZero J (fun T => C T - D T) := by
    intro S _ f x hx
    let y (i : X) := if i ∈ J then x i else 0
    have hy (i : X) : y i * y i = 0 := by
      by_cases hi : i ∈ J <;> simp [y, hi, hx]
    have trim (T : Finset X) :
        ∏ i ∈ T, y i = if T ⊆ J then ∏ i ∈ T, x i else 0 := by
      by_cases ht : T ⊆ J
      · rw [if_pos ht]
        exact prod_congr rfl fun i hi => if_pos (ht hi)
      · rw [if_neg ht]
        obtain ⟨i, hi, hi'⟩ := not_subset.mp ht
        exact prod_eq_zero hi (if_neg hi')
    have high (T : Finset X) (hT : j < T.card) : (∏ i ∈ T, y i) = 0 := by
      rw [trim, if_neg (fun h => not_le_of_gt hT ((card_le_card h).trans hJ))]
    have cut (U : Finset X → K) :
        (∑ T : Finset X, f (U T) * ∏ i ∈ T, y i) =
          ∑ T ∈ J.powerset, f (U T) * ∏ i ∈ T, x i := by
      simp only [trim, mul_ite, mul_zero, ← sum_filter, filter_subset_univ]
    have h := htest S f y hy high
    rw [cut, cut] at h
    simp only [map_sub, sub_mul, sum_sub_distrib, h, sub_self]
  exact sub_eq_zero.mp (hz.coeff J (mem_powerset_self J))

variable [DecidableEq I] [DecidableEq H]

/-- Coefficients of the sum of the complete-column monomials. -/
def columnCoeff (B : K) (J : Finset (I × H)) : K :=
  ∑ h, if J = graph (fun _ : I => h) then B else 0

omit [Fintype A] in
lemma column_expansion {S : Type*} [CommRing S] (f : K →+* S) (B : K)
    (x : I × H → S) :
    (∑ J : Finset (I × H), f (columnCoeff B J) * ∏ q ∈ J, x q) =
      ∑ h, f B * ∏ i, x (i, h) := by
  simp only [columnCoeff, map_sum, apply_ite f, map_zero, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, if_true]
  apply sum_congr rfl
  intro h _
  rw [graph, prod_image (fun _ _ _ _ h => congrArg Prod.fst h)]

variable {D : Type*}

/-- Universal evaluation form of the mixed-coefficient hypothesis.
Set `π = 0` and the generators to `1 + x` for square-zero variables.
Test in coefficient extensions where all monomials above degree `j` vanish.
This records the truncated identity without presupposing a coefficient formula. -/
def Mixed (π : K) (C : A → Matrix D D K) (n : A → I → H → ℕ) (B : Matrix D D K) : Prop :=
  ∀ (r s : D) (S : Type u) [CommRing S] (f : (K ⧸ Ideal.span ({π} : Set K)) →+* S)
    (x : I × H → S), (∀ q, x q * x q = 0) →
    (∀ T : Finset (I × H), Fintype.card I < T.card → (∏ q ∈ T, x q) = 0) →
    (∑ a, f (residue π (C a r s)) * ∏ i, ∏ h, (1 + x (i, h)) ^ n a i h) =
      ∑ h, f (residue π (B r s)) * ∏ i, x (i, h)

/-- Extract the degree-`j` coefficients from the universal truncated identity. -/
theorem Mixed.columnPattern {π : K} {C : A → Matrix D D K} {n : A → I → H → ℕ}
    {B : Matrix D D K} (hm : Mixed π C n B) : ColumnPattern π C n B := by
  intro J hJ
  ext r s
  have hj : squareCoeff (fun a => residue π (C a r s)) n J =
      columnCoeff (residue π (B r s)) J := by
    apply truncated_unique (Fintype.card I) _ _ _ J hJ.le
    intro S _ f x hx ht
    simp_rw [map_squareCoeff]
    rw [← square_expansion _ _ _ hx, column_expansion, hm r s S f x hx ht]
  simpa only [squareCoeff, columnCoeff, matrixCoeff, Matrix.sum_apply, Matrix.map_apply,
    Matrix.smul_apply, smul_eq_mul, mul_comm, Matrix.ite_apply, Matrix.zero_apply] using hj

/-- Full algebraic switch congruence from the mixed square-free identity.
The outside bits `d` may be arbitrary. The formula works entrywise over any
commutative ring and for any finite array. -/
theorem bitdiff_full {O : Type*} [Fintype O] (π : K) (C : A → Matrix D D K)
    (n : A → I → H → ℕ) (e : Bits I H) (B : Matrix D D K)
    (outside : A → O → ℕ) (d : O → Bool) (hm : Mixed π C n B) (r s : D) :
    let w := fun a => ∏ q, ((1 + π) ^ (d q).toNat) ^ outside a q
    π ^ (Fintype.card I + 1) ∣
      ((∑ η, sign K η • matrixZ π C w n e η) -
        π ^ Fintype.card I • ∑ h, (∏ i, gap K e i h) • B) r s :=
  matrix_bit_difference_mod π C _ n e B (fun a => outside_weight π (outside a) d)
    hm.columnPattern r s

end Uniqueness

#print axioms square_expansion
#print axioms squareCoeff_unique
#print axioms truncated_unique
#print axioms transversal_difference
#print axioms matrix_bit_difference
#print axioms matrix_bit_difference_mod
#print axioms bitdiff_full

end Selmer.Difference
