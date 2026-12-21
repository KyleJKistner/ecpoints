import Bridge.HaarFiniteGraded

/-!
# A finite coefficient test over the residue field

The arithmetic prescription can be stated entirely over ZMod p. Only the
degree-j square-free coefficients are used. Lower terms need not vanish.
The specialization in the coefficient quotient is kept separately.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite

open ECPoints.Statement ECPoints.Coef Selmer.Difference
open scoped Classical

variable {p : Nat.Primes} {k d m j l : ℕ}

/-- The residue field of the finite coefficient ring is the actual prime field. -/
def residueEquiv (p : Nat.Primes) (k : ℕ) (hm : 0 < m) :
    (Coeff p k m ⧸ Ideal.span {finitePi p k m}) ≃+* ZMod p.val := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have h : Ideal.span {finitePi p k m} = RingHom.ker (finiteResidue p k hm) := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, finiteResidue_eq_zero_iff]
  have hs : Function.Surjective (finiteResidue p k hm) :=
    (standard p.val k).C.residue_onto hm
  exact (Ideal.quotEquivOfEq h).trans (RingHom.quotientKerEquivOfSurjective hs)

@[simp] theorem residueEquiv_apply (hm : 0 < m) (x : Coeff p k m) :
    residueEquiv p k hm (residue (finitePi p k m) x) = finiteResidue p k hm x := rfl

section Pattern

variable {A O : Type} [Fintype A] [Fintype O]

/-- A finite list of matrix equalities in ZMod p. The required coefficient
is V on each complete column and zero on every other j-element set. -/
def ResidualPattern (C : A → ResidualMatrix p d) (n : A → Fin j → Fin l → ℕ)
    (V : ResidualMatrix p d) : Prop :=
  ∀ J : Finset (Fin j × Fin l), J.card = j →
    matrixCoeff C n J = ∑ h, if J = graph (fun _ : Fin j => h) then V else 0

theorem residualPattern_iff (hm : 0 < m)
    (C : A → Matrix (Fin d) (Fin d) (Coeff p k m)) (n : A → Fin j → Fin l → ℕ)
    (B : Matrix (Fin d) (Fin d) (Coeff p k m)) :
    ResidualPattern (fun a => (C a).map (finiteResidue p k hm)) n
        (B.map (finiteResidue p k hm)) ↔
      ColumnPattern (finitePi p k m) C n B := by
  let e := residueEquiv p k hm
  have he (x : Coeff p k m) : e (residue (finitePi p k m) x) = finiteResidue p k hm x := rfl
  constructor
  · intro h J hJ
    rw [Fintype.card_fin] at hJ
    ext i r
    apply e.injective
    have h' := congrArg (fun M => M i r) (h J hJ)
    simpa only [matrixCoeff, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Matrix.ite_apply, Matrix.zero_apply, map_sum, map_mul, map_prod,
      map_natCast, apply_ite e, map_zero, he] using h'
  · intro h J hJ
    ext i r
    have h' := congrArg (fun M => e (M i r)) (h J (hJ.trans (Fintype.card_fin j).symm))
    simpa only [matrixCoeff, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Matrix.ite_apply, Matrix.zero_apply, map_sum, map_mul, map_prod,
      map_natCast, apply_ite e, map_zero, he] using h'

/-- Use the archived entrywise congruence directly at the specified degree. -/
theorem inLayer_of_residualPattern {v : SkewHermMod p k d m}
    (hj : j < m) (B : Matrix (Fin d) (Fin d) (Coeff p k m))
    (hv : quotientEmbedding p k d m v = finitePi p k m ^ j • B)
    (C : A → Matrix (Fin d) (Fin d) (Coeff p k m)) (n : A → Fin j → Fin l → ℕ)
    (outside : A → O → ℕ) (w : O → Bool)
    (hp : ResidualPattern (fun a => (C a).map (finiteResidue p k (Nat.zero_lt_of_lt hj))) n
      (B.map (finiteResidue p k (Nat.zero_lt_of_lt hj))))
    (f : BitRows j l → SkewHermMod p k d m)
    (he : ∀ x, quotientEmbedding p k d m (f x) = evaluated (finitePi p k m) C n outside w x)
    (z : Fin j → (Fin l → Bool) × (Fin l → Bool)) :
    rowDiff j f z - ∑ h, bitProduct (columns j l z h) • v ∈ quotientLayer p k d m (j + 1) := by
  intro i r
  rw [map_sub, map_rowDiff, map_column_sum _ _ v B hv]
  simp_rw [he]
  have hpat := (residualPattern_iff (Nat.zero_lt_of_lt hj) C n B).mp hp
  let π := finitePi p k m
  simpa only [Fintype.card_fin, evaluated, matrixZ, term, selectRows] using
    matrix_bit_difference_mod π C _ n (copies z) B
      (fun a => outside_weight π (outside a) w) hpat i r

end Pattern

/-- Realization of one residue shape. No chosen lift to a skew matrix and
no character are part of this condition. -/
def RealizesShape {X : Type*} (hj : j < m) (l : ℕ) (code : X → SkewHermMod p k d m)
    (V : ResidualMatrix p d) : Prop :=
  ∃ (A O : Type) (_ : Fintype A) (_ : Fintype O)
    (C : A → Matrix (Fin d) (Fin d) (Coeff p k m)) (n : A → Fin j → Fin l → ℕ)
    (outside : A → O → ℕ) (e : (O → Bool) × BitRows j l ≃ X),
    ResidualPattern (fun a => (C a).map (finiteResidue p k (Nat.zero_lt_of_lt hj))) n V ∧
    ∀ w x, quotientEmbedding p k d m (code (e (w, x))) =
      evaluated (finitePi p k m) C n outside w x

/-- Every lift of a realized shape has the required difference identity
for characters that are trivial on the next layer. -/
theorem RealizesShape.hasArray {X : Type*} {hj : j < m}
    {code : X → SkewHermMod p k d m} {V : ResidualMatrix p d}
    (h : RealizesShape hj l code V) (hpos : 0 < j)
    {v : SkewHermMod p k d m} (hv : Leading hj v V) (ψ : AddChar (SkewHermMod p k d m) ℂ)
    (hne : ψ v ≠ 1) (hk : quotientLayer p k d m (j + 1) ≤ killed ψ) :
    HasArray m l ψ code := by
  obtain ⟨B, hb, rfl⟩ := hv
  obtain ⟨A, O, _, _, C, n, outside, e, hp, he⟩ := h
  refine ⟨j, Finset.mem_Icc.mpr ⟨hpos, hj.le⟩, v, hne, O → Bool,
    inferInstance, inferInstance, e, fun w z => ?_⟩
  let f := fun x => code (e (w, x))
  let leading := ∑ h, bitProduct (columns j l z h) • v
  have hkill : ψ (rowDiff j f z - leading) = 1 :=
    hk (inLayer_of_residualPattern hj B hb C n outside w hp f (he w) z)
  change ψ (rowDiff j f z) = ψ leading
  rw [← sub_add_cancel (rowDiff j f z) leading, AddChar.map_add_eq_mul, hkill, one_mul]

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.residueEquiv
#print axioms ECPoints.Conductor.HaarFinite.residualPattern_iff
#print axioms ECPoints.Conductor.HaarFinite.inLayer_of_residualPattern
#print axioms ECPoints.Conductor.HaarFinite.RealizesShape.hasArray
