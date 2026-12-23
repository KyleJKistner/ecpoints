import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Ring.Parity
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# The matrix calculations in the first variation and the correction step

All coefficient rings here are commutative star rings. We work with actual matrices
over the dual numbers, using a signed involution on the infinitesimal parameter.
The trace pairing, its chain identity, and the choice of dual bases are inputs.
No existence theorem for Selmer complexes, primes, or global comparison maps is
asserted. We characterize removable errors by entrywise divisibility, then deduce
this divisibility from unprojected pairings at pair-dependent quotient rings.
-/

set_option autoImplicit false

namespace Selmer.Pairing

open Matrix TrivSqZeroExt

variable {R ι : Type*}

section SignedStar

variable [CommRing R] [StarRing R]

/-- Open the scope `Selmer.Pairing` to use the involution
`(a + ε b)* = a* - ε b*` on dual numbers. -/
scoped instance signedStar : Star (DualNumber R) where
  star x := (star x.fst, -star x.snd)

@[simp] lemma fst_star_dual (x : DualNumber R) : (star x).fst = star x.fst := rfl

@[simp] lemma snd_star_dual (x : DualNumber R) : (star x).snd = -star x.snd := rfl

scoped instance signedStarRing : StarRing (DualNumber R) where
  star_involutive x := by
    apply TrivSqZeroExt.ext <;> simp
  star_add x y := by
    apply TrivSqZeroExt.ext <;> simp [neg_add, add_comm]
  star_mul x y := by
    apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul, neg_add, add_comm, mul_comm]

theorem star_eps : star (DualNumber.eps : DualNumber R) = -DualNumber.eps := by
  apply TrivSqZeroExt.ext <;> simp

end SignedStar

/-- The matrix `D + ε B`. -/
def deform (D B : Matrix ι ι R) : Matrix ι ι (DualNumber R) :=
  Matrix.of fun i j => (D i j, B i j)

@[simp] lemma deform_fst (D B : Matrix ι ι R) (i j : ι) :
    (deform D B i j).fst = D i j := rfl

@[simp] lemma deform_snd (D B : Matrix ι ι R) (i j : ι) :
    (deform D B i j).snd = B i j := rfl

lemma deform_inj {D B E C : Matrix ι ι R} :
    deform D B = deform E C ↔ D = E ∧ B = C := by
  constructor
  · intro h
    constructor
    · exact Matrix.ext fun i j => congrArg (fun M => (M i j).fst) h
    · exact Matrix.ext fun i j => congrArg (fun M => (M i j).snd) h
  · rintro ⟨rfl, rfl⟩
    rfl

variable [CommRing R]

lemma deform_mul [Fintype ι] (D B E C : Matrix ι ι R) :
    deform D B * deform E C = deform (D * E) (D * C + B * E) := by
  ext i j
  · simp [Matrix.mul_apply, fst_sum]
  · simp [Matrix.mul_apply, snd_sum, DualNumber.snd_mul, Finset.sum_add_distrib]

lemma deform_adjoint [StarRing R] (D B : Matrix ι ι R) :
    (deform D B)ᴴ = deform Dᴴ (-Bᴴ) := by
  ext i j <;> simp

@[simp] lemma deform_one [DecidableEq ι] :
    deform (1 : Matrix ι ι R) 0 = 1 := by
  ext i j <;> by_cases h : i = j <;> simp [Matrix.one_apply, h]

section Changes

variable [Fintype ι] [DecidableEq ι]

/-- Each admissible infinitesimal change of basis has inverse `1 - ε C`. -/
lemma change_isUnit (C : Matrix ι ι R) : IsUnit (deform 1 C) := by
  exact ⟨⟨deform 1 C, deform 1 (-C), by simp [deform_mul], by simp [deform_mul]⟩, rfl⟩

variable [StarRing R]

lemma change_formula (D B C : Matrix ι ι R) :
    (deform 1 C)ᴴ * deform D B * deform 1 C =
      deform D (B + (D * C - Cᴴ * D)) := by
  rw [deform_adjoint, deform_mul, deform_mul]
  simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

end Changes

section Halves

/-- No primality or domain hypothesis is needed for division by two. -/
lemma exists_half {p b : ℕ} (hp : Odd p) (hpb : (p : R) ^ b = 0) :
    ∃ t : R, t + t = 1 := by
  obtain ⟨k, hk⟩ := hp.pow (n := b)
  have hk' := congrArg (Nat.cast : ℕ → R) hk
  rw [Nat.cast_pow, hpb, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    two_mul] at hk'
  refine ⟨-(k : R), ?_⟩
  rw [← neg_add, neg_eq_iff_add_eq_zero]
  exact hk'.symm

lemma star_half [StarRing R] {t : R} (ht : t + t = 1) : star t = t := by
  have h := congrArg star ht
  rw [star_add, star_one] at h
  calc
    star t = star t * 1 := (mul_one _).symm
    _ = star t * (t + t) := by rw [ht]
    _ = (star t + star t) * t := by rw [mul_add, add_mul]
    _ = t := by rw [h, one_mul]

end Halves

section Allocation

/-- Give the entry to the row of smaller precision. Split all ties equally,
including the diagonal, so no ordering of the index type is required. -/
def allocate (c : ι → ℕ) (t : R) (E : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j =>
    if c i < c j then E i j else if c j < c i then 0 else t * E i j

/-- The congruence condition at the common precision of each pair. -/
def PairwiseDvd (p : R) (c : ι → ℕ) (E : Matrix ι ι R) : Prop :=
  ∀ i j, p ^ min (c i) (c j) ∣ E i j

lemma allocate_dvd {p : R} {c : ι → ℕ} {E : Matrix ι ι R}
    (hd : PairwiseDvd p c E) (t : R) (i j : ι) :
    p ^ c i ∣ allocate c t E i j := by
  have h := hd i j
  rcases lt_trichotomy (c i) (c j) with hlt | heq | hgt
  · rw [min_eq_left hlt.le] at h
    simpa [allocate, hlt] using h
  · rw [min_eq_left heq.le] at h
    simpa [allocate, heq] using dvd_mul_of_dvd_right h t
  · simp [allocate, hgt.asymm, hgt]

lemma allocate_add_adjoint [StarRing R] (c : ι → ℕ) {t : R} (ht : t + t = 1)
    {E : Matrix ι ι R} (he : Eᴴ = E) :
    allocate c t E + (allocate c t E)ᴴ = E := by
  ext i j
  have hij : star (E j i) = E i j := congrArg (fun M => M i j) he
  rcases lt_trichotomy (c i) (c j) with hlt | heq | hgt
  · simp [allocate, hlt, hlt.asymm]
  · have hh : t * E i j + t * E i j = E i j := by rw [← add_mul, ht, one_mul]
    simp [allocate, heq, star_half ht, hij, hh]
  · simp [allocate, hgt.asymm, hgt, hij]

end Allocation

section Blocks

/-! The index type is the disjoint union of the zero block and a pair for each
finite elementary divisor. Both parts may be empty. -/

variable {U V : Type*}

abbrev Index (U V : Type*) := U ⊕ (V × Bool)

def mate : Index U V → Index U V
  | .inl u => .inl u
  | .inr (v, s) => .inr (v, !s)

@[simp] lemma mate_mate (i : Index U V) : mate (mate i) = i := by
  rcases i with u | ⟨v, s⟩ <;> simp [mate]

def scale (p : R) (a : V → ℕ) : Index U V → R
  | .inl _ => 0
  | .inr (v, false) => p ^ a v
  | .inr (v, true) => -(p ^ a v)

def precision (U : Type*) (b : ℕ) (a : V → ℕ) : Index U V → ℕ
  | .inl _ => b
  | .inr (v, _) => min b (a v)

lemma pow_trunc {p : R} {b : ℕ} (hpb : p ^ b = 0) (n : ℕ) :
    p ^ min b n = p ^ n := by
  rcases le_total n b with h | h
  · rw [min_eq_right h]
  · have hh : p ^ b ∣ p ^ n := pow_dvd_pow _ h
    rw [min_eq_left h, hpb]
    rw [hpb, zero_dvd_iff] at hh
    exact hh.symm

lemma scale_dvd_iff {p : R} {b : ℕ} (hpb : p ^ b = 0) (a : V → ℕ)
    (i : Index U V) (x : R) :
    scale p a i ∣ x ↔ p ^ (precision U b a i) ∣ x := by
  rcases i with u | ⟨v, _ | _⟩ <;> simp [scale, precision, hpb, pow_trunc hpb]

variable [DecidableEq U] [DecidableEq V]

/-- The alternating matrix with a zero block indexed by `U` and blocks
`p^(a v) • !![0, 1; -1, 0]` indexed by `V`. -/
def baseMatrix (U : Type*) [DecidableEq U] (p : R) (a : V → ℕ) :
    Matrix (Index U V) (Index U V) R :=
  Matrix.of fun i j => if mate i = j then scale p a i else 0

lemma base_skew [StarRing R] {p : R} (hp : star p = p) (a : V → ℕ) :
    (baseMatrix U p a)ᴴ = -baseMatrix U p a := by
  ext i j
  by_cases h : mate i = j
  · subst j
    have hs : star (scale p a (mate i)) = -scale p a i := by
      rcases i with u | ⟨v, _ | _⟩ <;> simp [mate, scale, hp]
    simp [baseMatrix, hs]
  · have h' : mate j ≠ i := by
      intro hij
      apply h
      rw [← hij, mate_mate]
    simp [baseMatrix, h, h']

variable [Fintype U] [Fintype V]

lemma base_mul (p : R) (a : V → ℕ) (C : Matrix (Index U V) (Index U V) R)
    (i j : Index U V) : (baseMatrix U p a * C) i j = scale p a i * C (mate i) j := by
  simp [Matrix.mul_apply, baseMatrix, ite_mul]

/-- Exact characterization of products `D C` over the truncated ring.
This step never cancels a power of `p`, which can be a zero divisor. -/
lemma factor_iff {p : R} {b : ℕ} (hpb : p ^ b = 0) (a : V → ℕ)
    (Y : Matrix (Index U V) (Index U V) R) :
    (∃ C, baseMatrix U p a * C = Y) ↔
      ∀ i j, p ^ (precision U b a i) ∣ Y i j := by
  constructor
  · rintro ⟨C, rfl⟩ i j
    rw [base_mul, ← scale_dvd_iff hpb]
    exact dvd_mul_right _ _
  · intro hd
    have h : ∀ i j, ∃ z, Y i j = scale p a i * z :=
      fun i j => (scale_dvd_iff hpb a i _).mpr (hd i j)
    choose Z hZ using h
    refine ⟨Matrix.of fun i j => Z (mate i) j, ?_⟩
    ext i j
    rw [base_mul, Matrix.of_apply, mate_mate, ← hZ]

end Blocks

section Correction

variable [StarRing R]

lemma pairwise_symmetrization {p : R} (hp : star p = p) {c : ι → ℕ}
    {Y : Matrix ι ι R} (hd : ∀ i j, p ^ c i ∣ Y i j) :
    PairwiseDvd p c (Y + Yᴴ) := by
  intro i j
  rw [Matrix.add_apply, Matrix.conjTranspose_apply]
  apply dvd_add ((pow_dvd_pow p (min_le_left _ _)).trans (hd i j))
  obtain ⟨r, hr⟩ := hd j i
  rw [hr, StarMul.star_mul, star_pow, hp]
  exact dvd_mul_of_dvd_right (pow_dvd_pow p (min_le_right _ _)) _

/-- An admissible change is a unit which reduces to the identity. -/
def Corrects [Fintype ι] [DecidableEq ι] (D old target : Matrix ι ι R) : Prop :=
  ∃ V : Matrix ι ι (DualNumber R), IsUnit V ∧ V.map fst = 1 ∧
    Vᴴ * deform D old * V = deform D target

lemma corrects_iff [Fintype ι] [DecidableEq ι] {D : Matrix ι ι R} (hd : Dᴴ = -D)
    (old target : Matrix ι ι R) :
    Corrects D old target ↔ ∃ C, target - old = D * C + (D * C)ᴴ := by
  have step (C : Matrix ι ι R) :
      (deform 1 C)ᴴ * deform D old * deform 1 C = deform D target ↔
        target - old = D * C + (D * C)ᴴ := by
    rw [change_formula, deform_inj, Matrix.conjTranspose_mul, hd, mul_neg,
      ← sub_eq_add_neg, sub_eq_iff_eq_add']
    simp [eq_comm]
  constructor
  · rintro ⟨V, _, hV, heq⟩
    refine ⟨V.map snd, (step _).mp ?_⟩
    have h : deform 1 (V.map snd) = V := by
      rw [← hV]
      rfl
    rw [h]
    exact heq
  · rintro ⟨C, hC⟩
    exact ⟨deform 1 C, change_isUnit C, rfl, (step _).mpr hC⟩

variable {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype U] [Fintype V]

/-- Algebraic error removal, with its converse. For an odd integer `p` annihilating
the ring to order `b`, the removable errors are precisely the Hermitian errors
divisible at each pair's common precision. The matrix `D` is the explicit block
matrix above, with unrestricted elementary divisors. -/
theorem block_correction_iff {p b : ℕ} (hp : Odd p) (hpb : (p : R) ^ b = 0)
    (a : V → ℕ) (old target : Matrix (Index U V) (Index U V) R) :
    Corrects (baseMatrix U (p : R) a) old target ↔
      (target - old)ᴴ = target - old ∧
      PairwiseDvd (p : R) (precision U b a) (target - old) := by
  have hp' : star (p : R) = (p : R) := by simp
  rw [corrects_iff (base_skew hp' a)]
  constructor
  · rintro ⟨C, hC⟩
    rw [hC]
    exact ⟨by simp [add_comm],
      pairwise_symmetrization hp' ((factor_iff hpb a _).mp ⟨C, rfl⟩)⟩
  · rintro ⟨hE, hd⟩
    obtain ⟨t, ht⟩ := exists_half hp hpb
    obtain ⟨C, hC⟩ := (factor_iff hpb a _).mpr (allocate_dvd hd t)
    refine ⟨C, ?_⟩
    rw [hC, allocate_add_adjoint _ ht hE]

end Correction

#print axioms block_correction_iff

section FirstVariation

/-!
For column vectors, use `yᴴ A x` for the degree-two-against-one block and
`yᴴ Q x` for the degree-one-against-two block. The chain identity is then
`A D = Dᴴ Q`. Each of these blocks may vary over the dual numbers. -/

variable [Fintype ι]

/-- Degree-two-against-one block after skew projection, with `t = 1/2`. -/
def projection [StarRing R] (t : R) (A Q : Matrix ι ι R) : Matrix ι ι R := t • (A - Qᴴ)

/-- A cycle condition for a single standard basis vector. -/
def Cycle (D : Matrix ι ι R) (i : ι) : Prop := ∀ k, D k i = 0

/-- The chain identity and dual bases force the old differential to be skew. -/
lemma skew_of_chain [StarRing R] [DecidableEq ι] {t : R} (ht : t + t = 1) {A Q D : Matrix ι ι R}
    (hchain : A * D = Dᴴ * Q) (hnorm : projection t A Q = 1) :
    Dᴴ = -D := by
  have hchain' := congrArg Matrix.conjTranspose hchain
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] at hchain'
  unfold projection at hnorm
  have hnorm' := congrArg Matrix.conjTranspose hnorm
  rw [Matrix.conjTranspose_smul, star_half ht, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one] at hnorm'
  calc
    Dᴴ = Dᴴ * 1 := (mul_one _).symm
    _ = Dᴴ * (t • (Aᴴ - Q)) := by rw [hnorm']
    _ = t • (Qᴴ * D - A * D) := by rw [Matrix.mul_smul, mul_sub, hchain', hchain]
    _ = -(t • ((A - Qᴴ) * D)) := by rw [sub_mul, ← smul_neg, neg_sub]
    _ = -D := by rw [← Matrix.smul_mul, hnorm, one_mul]

/-- The two coefficient identities come from one chain identity over dual numbers.
The minus on `Bᴴ` comes from the involution on the parameter. -/
lemma chain_coefficients [StarRing R] {A A₁ Q Q₁ D B : Matrix ι ι R}
    (hchain : deform A A₁ * deform D B = (deform D B)ᴴ * deform Q Q₁) :
    A * D = Dᴴ * Q ∧ A * B + A₁ * D = Dᴴ * Q₁ + (-Bᴴ) * Q := by
  rw [deform_adjoint, deform_mul, deform_mul, deform_inj] at hchain
  exact hchain

lemma Cycle.right {D : Matrix ι ι R} {i : ι} (hi : Cycle D i)
    (M : Matrix ι ι R) (j : ι) : (M * D) j i = 0 := by
  simp [Matrix.mul_apply, hi _]

lemma Cycle.left [StarRing R] {D : Matrix ι ι R} {i : ι} (hi : Cycle D i)
    (M : Matrix ι ι R) (j : ι) : (Dᴴ * M) i j = 0 := by
  simp [Matrix.mul_apply, hi _]

/-- Every matrix of lifts of the old basis has first variation `B + D L`.
On the columns with `D eᵢ = 0` this is a connecting representative. -/
lemma lifted_differential [DecidableEq ι] (D B : Matrix ι ι R)
    {W : Matrix ι ι (DualNumber R)} (hW : W.map fst = 1) :
    deform D B * W = deform D (B + D * W.map snd) := by
  have hw : deform 1 (W.map snd) = W := by rw [← hW]; rfl
  calc
    deform D B * W = deform D B * deform 1 (W.map snd) := by rw [hw]
    _ = _ := by rw [deform_mul, mul_one, mul_one, add_comm]

lemma chain_at_cycles [StarRing R] {A A₁ Q Q₁ D B : Matrix ι ι R}
    (hchain : deform A A₁ * deform D B = (deform D B)ᴴ * deform Q Q₁)
    {i j : ι} (hi : Cycle D i) (hj : Cycle D j) :
    (A * B) j i = -(Bᴴ * Q) j i := by
  have h := congrArg (fun M => M j i) (chain_coefficients hchain).2
  simpa only [Matrix.add_apply, hi.right, hj.left, add_zero, zero_add,
    neg_mul, Matrix.neg_apply] using h

variable [StarRing R] [DecidableEq ι]

/-- Read the first coefficient at two cycle columns. Any `D L` can be added
to the representative. Both projected and unprojected calculations
are insensitive to this change at the indicated entries. -/
lemma read_any_rep {t : R} (ht : t + t = 1) {A A₁ Q Q₁ D B : Matrix ι ι R}
    (hchain : deform A A₁ * deform D B = (deform D B)ᴴ * deform Q Q₁)
    (hnorm : projection t A Q = 1) {i j : ι} (hi : Cycle D i) (hj : Cycle D j)
    (L : Matrix ι ι R) :
    let X := B + D * L
    let T := (A * X)ᵀ
    (projection t A Q * X) j i = B j i ∧ B j i = t * (T i j + star (T j i)) := by
  have h0 := (chain_coefficients hchain).1
  have hD := skew_of_chain ht h0 hnorm
  have hind (x y : ι) (hx : Cycle D x) :
      (A * (B + D * L)) x y = (A * B) x y := by
    rw [mul_add, ← mul_assoc, h0, mul_assoc, Matrix.add_apply, hx.left, add_zero]
  have hflip : (Qᴴ * B) j i = -star ((A * B) i j) := by
    rw [chain_at_cycles hchain hj hi, star_neg, neg_neg]
    change (Qᴴ * B) j i = ((Bᴴ * Q)ᴴ) j i
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  dsimp only
  constructor
  · have hzero := hj.left L i
    rw [hD, neg_mul, Matrix.neg_apply, neg_eq_zero] at hzero
    rw [hnorm, one_mul, Matrix.add_apply, hzero, add_zero]
  · rw [Matrix.transpose_apply, Matrix.transpose_apply, hind _ _ hj, hind _ _ hi]
    calc
      B j i = (projection t A Q * B) j i := by rw [hnorm, one_mul]
      _ = t * ((A * B) j i + star ((A * B) i j)) := by
        rw [projection, Matrix.smul_mul, sub_mul, Matrix.smul_apply, Matrix.sub_apply,
          hflip, sub_neg_eq_add, smul_eq_mul]

/-- Matrix version of (2.6), for *any* lifts of the old basis.
Here `T i j` is the unprojected pairing of the connecting representative of
the `i`-th vector against the `j`-th vector. No other columns need be cycles. -/
theorem read_variation {t : R} (ht : t + t = 1) {A A₁ Q Q₁ D B : Matrix ι ι R}
    (hchain : deform A A₁ * deform D B = (deform D B)ᴴ * deform Q Q₁)
    (hnorm : projection t A Q = 1) {i j : ι} (hi : Cycle D i) (hj : Cycle D j)
    {W : Matrix ι ι (DualNumber R)} (hW : W.map fst = 1) :
    let X := (deform D B * W).map snd
    let T := (A * X)ᵀ
    (projection t A Q * X) j i = B j i ∧ B j i = t * (T i j + star (T j i)) := by
  rw [lifted_differential D B hW]
  exact read_any_rep ht hchain hnorm hi hj (W.map snd)

end FirstVariation

#print axioms read_variation

section Truncation

/-- Reduction at a single precision. -/
abbrev Trunc (R : Type*) [CommRing R] (p m : ℕ) :=
  R ⧸ Ideal.span ({(p : R) ^ m} : Set R)

def reduce (R : Type*) [CommRing R] (p m : ℕ) : R →+* Trunc R p m :=
  Ideal.Quotient.mk _

lemma reduce_zero_iff (p m : ℕ) (x : R) :
    reduce R p m x = 0 ↔ (p : R) ^ m ∣ x :=
  Ideal.Quotient.eq_zero_iff_dvd _ _

/-- Conjugation descends since `p^m` is fixed. -/
def truncConj (R : Type*) [CommRing R] [StarRing R] (p m : ℕ) :
    Trunc R p m →+* Trunc R p m :=
  Ideal.Quotient.lift _ ((reduce R p m).comp (starRingEnd R)) (by
    intro x hx
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hx
    change reduce R p m (star x) = 0
    rw [reduce_zero_iff, hr, StarMul.star_mul, star_pow, star_natCast]
    exact dvd_mul_left _ _)

scoped instance truncStar [StarRing R] (p m : ℕ) : Star (Trunc R p m) where
  star := truncConj R p m

lemma star_reduce [StarRing R] (p m : ℕ) (x : R) :
    star (reduce R p m x) = reduce R p m (star x) := rfl

scoped instance truncStarRing [StarRing R] (p m : ℕ) : StarRing (Trunc R p m) where
  star_involutive x := by
    obtain ⟨y, rfl⟩ := (show Function.Surjective (reduce R p m) from
      Ideal.Quotient.mk_surjective) x
    rw [star_reduce, star_reduce, star_star]
  star_mul x y := (map_mul (truncConj R p m) x y).trans (mul_comm _ _)
  star_add x y := map_add (truncConj R p m) x y

variable {U V : Type*} [DecidableEq U] [DecidableEq V]

omit [DecidableEq U] [DecidableEq V] in
lemma precision_mate (b : ℕ) (a : V → ℕ) (i : Index U V) :
    precision U b a (mate i) = precision U b a i := by
  rcases i with u | ⟨v, s⟩ <;> rfl

/-- A basis vector really is a cycle after reducing to any allowed precision. -/
lemma cycle_at_precision {p b m : ℕ} (hpb : (p : R) ^ b = 0) (a : V → ℕ)
    (i : Index U V) (hm : m ≤ precision U b a i) :
    Cycle ((baseMatrix U (p : R) a).map (reduce R p m)) i := by
  intro j
  by_cases h : mate j = i
  · rw [← h, precision_mate] at hm
    rw [Matrix.map_apply, reduce_zero_iff, baseMatrix, Matrix.of_apply, if_pos h]
    apply (pow_dvd_pow (p : R) hm).trans
    rw [← scale_dvd_iff hpb]
  · simp [baseMatrix, h]

end Truncation

section Synthesis

variable [StarRing R]

lemma deform_skew_iff (D B : Matrix ι ι R) :
    (deform D B)ᴴ = -deform D B ↔ Dᴴ = -D ∧ Bᴴ = B := by
  have h : -deform D B = deform (-D) (-B) := rfl
  rw [h, deform_adjoint, deform_inj, neg_inj]

/-- The exact algebraic input to the readout at *one* precision. The two
unprojected pairing blocks may have arbitrary first-order variations, subject
to the chain identity. `W` is a choice of lifts of the degree-one basis. -/
structure PairTrace [Fintype ι] [DecidableEq ι] (D B : Matrix ι ι R) where
  t : R
  half : t + t = 1
  A : Matrix ι ι R
  A₁ : Matrix ι ι R
  Q : Matrix ι ι R
  Q₁ : Matrix ι ι R
  W : Matrix ι ι (DualNumber R)
  chain : deform A A₁ * deform D B = (deform D B)ᴴ * deform Q Q₁
  normalized : projection t A Q = 1
  lifts : W.map fst = 1

/-- Unprojected `T`, with the connecting argument indexed first. -/
def PairTrace.values [Fintype ι] [DecidableEq ι] {D B : Matrix ι ι R}
    (P : PairTrace D B) : Matrix ι ι R :=
  (P.A * (deform D B * P.W).map snd)ᵀ

lemma PairTrace.read [Fintype ι] [DecidableEq ι] {D B : Matrix ι ι R}
    (P : PairTrace D B) {i j : ι} (hi : Cycle D i) (hj : Cycle D j) :
    B j i = P.t * (P.values i j + star (P.values j i)) :=
  (read_variation P.half P.chain P.normalized hi hj P.lifts).2

variable {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype U] [Fintype V]

/-- Combine (2.6) with the removal of the Hermitian error in Lemma 3.2.

The arithmetic input `hvalues` identifies the unprojected traces in the two
orientations of each pair. It refers to the actual quotient by `p^min(cᵢ,cⱼ)`.
Neither the cycle hypotheses, nor a lift of pairwise errors to a common
correction matrix, nor any freeness of old cohomology is assumed. -/
theorem correction_from_pairings {p b : ℕ} (hp : Odd p) (hpb : (p : R) ^ b = 0)
    (a : V → ℕ) (old : Matrix (Index U V) (Index U V) R)
    (traces : ∀ i j,
      let f := reduce R p (min (precision U b a i) (precision U b a j))
      PairTrace ((baseMatrix U (p : R) a).map f) (old.map f))
    (target : Matrix (Index U V) (Index U V) R)
    (hskew : (deform (baseMatrix U (p : R) a) old)ᴴ =
      -deform (baseMatrix U (p : R) a) old)
    (htarget : targetᴴ = target)
    (hvalues : ∀ i j,
      let m := min (precision U b a i) (precision U b a j)
      let f := reduce R p m
      (traces i j).values i j = f (target j i) ∧ (traces i j).values j i = f (target i j)) :
    Corrects (baseMatrix U (p : R) a) old target := by
  apply (block_correction_iff hp hpb a old target).mpr
  constructor
  · rw [Matrix.conjTranspose_sub, htarget, ((deform_skew_iff _ _).mp hskew).2]
  · intro i j
    obtain ⟨hij, hji⟩ := hvalues i j
    have hi := cycle_at_precision hpb a i (min_le_left _ (precision U b a j))
    have hj := cycle_at_precision hpb a j (min_le_right (precision U b a i) _)
    have h := (traces i j).read hj hi
    have hs : star (target j i) = target i j := congrArg (fun M => M i j) htarget
    rw [hji, hij, star_reduce, hs, mul_add, ← add_mul, (traces i j).half, one_mul] at h
    rw [Matrix.sub_apply, ← reduce_zero_iff, map_sub, sub_eq_zero]
    exact h.symm

end Synthesis

#print axioms correction_from_pairings


section Lift

variable {S : Type*} [CommRing S]

/-- Coefficient change that fixes the infinitesimal parameter. -/
def mapDual (f : S →+* R) : DualNumber S →+* DualNumber R where
  toFun x := (f x.fst, f x.snd)
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp <;> rfl
  map_mul' x y := by apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul] <;> rfl

lemma map_deform (f : S →+* R) (D B : Matrix ι ι S) :
    (deform D B).map (mapDual f) = deform (D.map f) (B.map f) := rfl

variable [Fintype ι] [DecidableEq ι]

/-- Lift an admissible infinitesimal basis change through a surjective ring map.
Only its linear coefficient needs to be lifted. -/
lemma lift_change (f : S →+* R) (hf : Function.Surjective f)
    {V : Matrix ι ι (DualNumber R)} (hV : V.map fst = 1) :
    ∃ W : Matrix ι ι (DualNumber S), IsUnit W ∧ W.map fst = 1 ∧ W.map (mapDual f) = V := by
  choose C hC using (fun i j => hf (V i j).snd)
  refine ⟨deform 1 (Matrix.of C), change_isUnit _, rfl, ?_⟩
  have h : (Matrix.of C).map f = V.map snd := Matrix.ext hC
  have h1 : (1 : Matrix ι ι S).map f = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [map_deform, h, h1, ← hV]
  rfl

variable [StarRing R] [StarRing S]

/-- Lift the correction from a truncated coefficient ring. For any lift of the
input differential, the lifted congruence has the prescribed specialization.
There is no assertion about coefficients beyond the chosen truncation. -/
theorem lift_correction (f : S →+* R) (hf : Function.Surjective f)
    (hstar : ∀ x, f (star x) = star (f x))
    {D old target : Matrix ι ι R} (hc : Corrects D old target)
    {M : Matrix ι ι (DualNumber S)} (hM : M.map (mapDual f) = deform D old) :
    ∃ W : Matrix ι ι (DualNumber S), IsUnit W ∧ W.map fst = 1 ∧
      (Wᴴ * M * W).map (mapDual f) = deform D target := by
  obtain ⟨V, _, hV, heq⟩ := hc
  obtain ⟨W, hunit, hW, hWV⟩ := lift_change f hf hV
  have hs : Function.Semiconj (mapDual f) star star := by
    intro x
    apply TrivSqZeroExt.ext
    · exact hstar x.fst
    · change f (-star x.snd) = -star (f x.snd)
      rw [map_neg, hstar]
  refine ⟨W, hunit, hW, ?_⟩
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.conjTranspose_map _ hs, hM, hWV, heq]

end Lift

#print axioms lift_correction

end Selmer.Pairing
