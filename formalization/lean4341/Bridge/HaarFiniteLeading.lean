import Bridge.HaarFiniteParity

/-!
# Leading coefficients of the concrete finite skew-Hermitian quotient

At 0 < j < m every class in layer j has a well-defined residual matrix.
Two such classes have the same matrix exactly when their difference belongs
to layer j+1. At odd primes, all shapes of the required parity occur.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite

open ECPoints.Coef ECPoints.Statement
open scoped Classical

variable {p : Nat.Primes} {k d m j : ℕ}

abbrev Coeff (p : Nat.Primes) (k m : ℕ) := CycloRing p k ⧸ Ideal.span {piPow p k m}

abbrev ResidualMatrix (p : Nat.Primes) (d : ℕ) := Matrix (Fin d) (Fin d) (ZMod p.val)

abbrev quotientLayer (p : Nat.Primes) (k d m j : ℕ) : AddSubgroup (SkewHermMod p k d m) :=
  layer (finitePi p k m) (quotientEmbedding p k d m) j

/-- The actual quotient is trivial at precisions zero and one. -/
theorem quotient_subsingleton (p : Nat.Primes) (k d : ℕ) (hm : m ≤ 1) :
    Subsingleton (SkewHermMod p k d m) := by
  have hzero (x : SkewHermMod p k d m) : x = 0 := by
    have h : x ∈ quotientLayer p k d m m :=
      layer_antitone _ _ hm (quotient_first p k d m x)
    rw [quotientLayer, quotient_terminal] at h
    exact h
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

theorem two_ne_zero_of_odd (hp : 3 ≤ p.val) : (2 : ZMod p.val) ≠ 0 := by
  have h : ¬p.val ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp
  simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 2 p.val).mp h

theorem finitePi_eq (p : Nat.Primes) (k m : ℕ) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    finitePi p k m = Ideal.Quotient.mk (Ideal.span {piPow p k m}) (standard p.val k).C.π := by
  simp only [finitePi, piPow, pow_one]

/-- The leading coefficient is taken in the prime field. -/
def finiteResidue (p : Nat.Primes) (k : ℕ) (hm : 0 < m) : Coeff p k m →+* ZMod p.val :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  (standard p.val k).C.residue hm

theorem finiteResidue_eq_zero_iff (hm : 0 < m) (x : Coeff p k m) :
    finiteResidue p k hm x = 0 ↔ finitePi p k m ∣ x := by
  have : Fact p.val.Prime := ⟨p.property⟩
  rw [finitePi_eq]
  exact (standard p.val k).C.residue_kernel hm x

theorem higher_iff_zero (hj : j < m) (x : Coeff p k m) :
    finitePi p k m ^ (j + 1) ∣ finitePi p k m ^ j * x ↔
      finiteResidue p k (Nat.zero_lt_of_lt hj) x = 0 := by
  have : Fact p.val.Prime := ⟨p.property⟩
  rw [finitePi_eq]
  exact coeff_higher_iff (standard p.val k).C hj x

/-- The leading matrix of x in degree j is A. This predicate uses actual
entrywise reduction of the quotient, independently of its representative. -/
def Leading (hj : j < m) (x : SkewHermMod p k d m) (A : ResidualMatrix p d) : Prop :=
  ∃ B : Matrix (Fin d) (Fin d) (Coeff p k m),
    quotientEmbedding p k d m x = finitePi p k m ^ j • B ∧
      B.map (finiteResidue p k (Nat.zero_lt_of_lt hj)) = A

theorem exists_leading (hj : j < m) (x : SkewHermMod p k d m)
    (hx : x ∈ quotientLayer p k d m j) : ∃ A, Leading hj x A := by
  obtain ⟨B, hB⟩ := InLayer.factor hx
  exact ⟨_, B, hB, rfl⟩

namespace Leading

variable {hj : j < m} {x y : SkewHermMod p k d m} {A B : ResidualMatrix p d}

theorem mem (h : Leading hj x A) : x ∈ quotientLayer p k d m j := by
  obtain ⟨M, he, _⟩ := h
  intro i r
  rw [he, Matrix.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

theorem shape (h : Leading hj x A) : Shape j A := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let C := (standard p.val k).C
  obtain ⟨M, he, rfl⟩ := h
  rw [finitePi_eq] at he
  obtain ⟨U, rfl⟩ := skewHermQuot_surjective p k d m x
  let M' : Matrix (Fin d) (Fin d) (C.R m) := M
  have hu : U.1.map (C.fJ m) = C.fJ m C.π ^ j • M' := he
  refine shape_of_skew C ZMod.intCast_surjective hj M' ?_
  rw [← hu]
  ext i r
  change star (C.fJ m (U.1 r i)) = -C.fJ m (U.1 i r)
  rw [← C.starf, ← map_neg]
  exact congrArg (C.fJ m) (congrFun (congrFun U.2.2 i) r)

theorem diag_zero (h : Leading hj x A) (hp : 3 ≤ p.val) (he : Even j) (i : Fin d) :
    A i i = 0 :=
  h.shape.diagonal he (two_ne_zero_of_odd hp) i

theorem zero_iff (h : Leading hj x A) :
    A = 0 ↔ x ∈ quotientLayer p k d m (j + 1) := by
  obtain ⟨M, he, rfl⟩ := h
  constructor
  · intro hz i r
    rw [he, Matrix.smul_apply, smul_eq_mul, higher_iff_zero hj]
    exact congrFun (congrFun hz i) r
  · intro hmem
    ext i r
    have hd := hmem i r
    rw [he, Matrix.smul_apply, smul_eq_mul, higher_iff_zero hj] at hd
    exact hd

theorem add (h : Leading hj x A) (h' : Leading hj y B) : Leading hj (x + y) (A + B) := by
  obtain ⟨M, he, rfl⟩ := h
  obtain ⟨N, he', rfl⟩ := h'
  refine ⟨M + N, by rw [map_add, he, he', smul_add], ?_⟩
  ext i r
  exact map_add (finiteResidue p k (Nat.zero_lt_of_lt hj)) (M i r) (N i r)

theorem sub (h : Leading hj x A) (h' : Leading hj y B) : Leading hj (x - y) (A - B) := by
  obtain ⟨M, he, rfl⟩ := h
  obtain ⟨N, he', rfl⟩ := h'
  refine ⟨M - N, by rw [map_sub, he, he', smul_sub], ?_⟩
  ext i r
  exact map_sub (finiteResidue p k (Nat.zero_lt_of_lt hj)) (M i r) (N i r)

theorem eq_iff (h : Leading hj x A) (h' : Leading hj y B) :
    A = B ↔ x - y ∈ quotientLayer p k d m (j + 1) := by
  rw [← sub_eq_zero, (h.sub h').zero_iff]

theorem unique (h : Leading hj x A) (h' : Leading hj x B) : A = B :=
  (h.eq_iff h').mpr (by rw [sub_self]; exact AddSubgroup.zero_mem _)

end Leading

/-- Every residue shape of the appropriate parity is realized by a quotient
class. This is the only lifting step that needs the odd-prime condition. -/
theorem exists_class_of_shape (hp : 3 ≤ p.val) (k : ℕ) (hpos : 0 < j) (hj : j < m)
    (A : ResidualMatrix p d) (ha : Shape j A) :
    ∃ x : SkewHermMod p k d m, Leading hj x A := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let C := (standard p.val k).C
  obtain ⟨B, hs, he⟩ := lift_shape C ZMod.intCast_surjective (two_ne_zero_of_odd hp) A ha
  let U : SkewHerm p k d := ⟨C.π ^ j • B,
    fun i r => dvd_mul_of_dvd_left (dvd_pow_self _ hpos.ne') (B i r), hs⟩
  refine ⟨skewHermQuot p k d m U, B.map (C.fJ m), ?_, ?_⟩
  · rw [finitePi_eq]
    ext i r
    change C.fJ m (C.π ^ j * B i r) = C.fJ m C.π ^ j * C.fJ m (B i r)
    rw [map_mul, map_pow]
  · exact he

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.quotient_subsingleton
#print axioms ECPoints.Conductor.HaarFinite.Leading.shape
#print axioms ECPoints.Conductor.HaarFinite.Leading.diag_zero
#print axioms ECPoints.Conductor.HaarFinite.Leading.eq_iff
#print axioms ECPoints.Conductor.HaarFinite.exists_class_of_shape
