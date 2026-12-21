import Selmer.Comparison

/-!
# A two-column test of the transpose in the comparison

The base ring has a signed coordinate u, and the differential uses a
second signed coordinate ε.  Multiplying the two pairing blocks by 1 + u
leaves their skew projection unchanged but makes the raw product genuinely
non-Hermitian.  We compare both orientations before and after projection.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.MatrixWitness
open Comparison Matrix DualNumber TrivSqZeroExt
open scoped Selmer.Pairing

section Standard
variable {E ι : Type*} [CommRing E] [StarRing E] [Fintype ι]
  (M : Matrix ι ι E) (hM : Mᴴ = -M) (k : E)

/-- The scalar multiple of the standard sesquilinear pairing. -/
def form (ι : Type*) [Fintype ι] (k : E) : (ι → E) →+ (ι → E) →+ E :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => k * (star y ⬝ᵥ x))
    (by intros; dsimp only; rw [star_add, add_dotProduct, mul_add]))
    (by intros; apply AddMonoidHom.ext; intro y; simp [dotProduct_add, mul_add])

def cups (hM : Mᴴ = -M) (k : E) : Cups (Normalize.differential M) where
  P := form ι k
  Q := -form ι k
  pL s x y := by
    change k * (star y ⬝ᵥ s • x) = s * (k * (star y ⬝ᵥ x))
    rw [dotProduct_smul, smul_eq_mul, mul_left_comm]
  pR s x y := by
    change k * (star (s • y) ⬝ᵥ x) = star s * (k * (star y ⬝ᵥ x))
    rw [star_smul, smul_dotProduct, smul_eq_mul, mul_left_comm]
  qL s x y := by
    change -(k * (star y ⬝ᵥ s • x)) = s * -(k * (star y ⬝ᵥ x))
    rw [dotProduct_smul, smul_eq_mul, mul_left_comm, mul_neg]
  qR s x y := by
    change -(k * (star (s • y) ⬝ᵥ x)) = star s * -(k * (star y ⬝ᵥ x))
    rw [star_smul, smul_dotProduct, smul_eq_mul, mul_left_comm, mul_neg]
  chain x y := by
    change k * (star y ⬝ᵥ M *ᵥ x) = -(k * (star (M *ᵥ y) ⬝ᵥ x))
    rw [dotProduct_mulVec, star_mulVec, hM, vecMul_neg, neg_dotProduct, mul_neg, neg_neg]

variable [DecidableEq ι]

def frame : Frame (Normalize.differential M) M where
  X i := Pi.single i 1
  Y i := Pi.single i 1
  columns i := by
    change M *ᵥ Pi.single i 1 = _
    rw [mulVec_single_one]
    funext j
    simp [Finset.sum_apply, Pi.single_apply]

lemma blockA : (frame M).A (cups M hM k) = k • (1 : Matrix ι ι E) := by
  apply Matrix.ext
  intro j i
  change k * (star (Pi.single j 1 : ι → E) ⬝ᵥ Pi.single i 1) = _
  rw [← Pi.single_star, star_one, single_dotProduct, one_mul, Pi.single_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]

lemma blockQ : (frame M).Q (cups M hM k) = -(k • (1 : Matrix ι ι E)) := by
  rw [← blockA M hM]
  rfl

lemma projection {t : E} (ht : t + t = 1) (hk : k + star k = 1 + 1) :
    Pairing.projection t ((frame M).A (cups M hM k)) ((frame M).Q (cups M hM k)) = 1 := by
  rw [Pairing.projection, blockA, blockQ, conjTranspose_neg, conjTranspose_smul,
    conjTranspose_one, sub_neg_eq_add, ← add_smul, hk, smul_smul, mul_add, mul_one,
    ht, one_smul]

end Standard

section Variation
variable {R ι : Type*} [CommRing R] [StarRing R] [Fintype ι] [DecidableEq ι]
  (H : Matrix ι ι R) (hH : Hᴴ = H) (k t : R)

def M := Pairing.deform 0 H

omit [Fintype ι] [DecidableEq ι] in
theorem skew (hH : Hᴴ = H) : (M H)ᴴ = -M H :=
  (Pairing.deform_skew_iff 0 H).mpr ⟨by simp, hH⟩

def B (hH : Hᴴ = H) (k : R) := cups (M H) (skew H hH) (inl k)
def F := frame (M H)
def I (R : Type*) [CommRing R] : Ideal R[ε] := Ideal.span {(ε : R[ε])}

omit [StarRing R] in
lemma square_zero : I R ^ 2 = ⊥ := by
  rw [I, Ideal.span_singleton_pow, pow_two, eps_mul_eps, Ideal.span_singleton_eq_bot]

omit [StarRing R] [Fintype ι] [DecidableEq ι] in
lemma minimal : (M H).map (Ideal.Quotient.mk (I R)) = 0 := by
  apply Normalize.zero_mod_iff.mpr
  intro i j
  rw [I, Ideal.mem_span_singleton]
  refine ⟨inl (H i j), ?_⟩
  apply TrivSqZeroExt.ext <;> simp [M, DualNumber.snd_mul]

theorem normalize (ht : t + t = 1) (hk : k + star k = 1 + 1) :
    let C := B H hH k
    Normalize.Normalized (I R) (inl t) ((F H).A C) ((F H).Q C) (M H) 1
      ((F H).matrix C (inl t)) := by
  have hh : (inl t : R[ε]) + inl t = 1 := by
    apply TrivSqZeroExt.ext <;> simp [ht]
  have kk : (inl k : R[ε]) + star (inl k : R[ε]) = 1 + 1 := by
    apply TrivSqZeroExt.ext <;> simp [hk]
  let C := B H hH k
  have hp : Pairing.projection (inl t) ((F H).A C) ((F H).Q C) = 1 :=
    projection (M H) (skew H hH) (inl k) hh kk
  have hr : IsUnit ((Pairing.projection (inl t) ((F H).A C) ((F H).Q C)).map
      (Ideal.Quotient.mk (I R))) := by
    rw [hp, Matrix.map_one _ (map_zero _) (map_one _)]
    exact isUnit_one
  have h := (F H).normalized C hh square_zero hr (minimal H)
  rw [hp] at h
  exact h

/-- The first argument of the raw product is the connecting column. -/
def raw (hH : Hᴴ = H) (k : R) : Matrix ι ι R := .of fun i j =>
  ((B H hH k).P (Normalize.differential (M H) ((F H).X i)) ((F H).X j)).snd

lemma raw_entry (i j : ι) : raw H hH k i j = k * H j i := by
  rw [raw, Matrix.of_apply, ← Frame.left_entry, B, F, blockA, Matrix.smul_mul,
    one_mul, Matrix.smul_apply, smul_eq_mul]
  simp [M, DualNumber.snd_mul]

def average (t : R) (T : Matrix ι ι R) := t • (T + Tᴴ)

/-- Apply the readout theorem to the normalized frame. -/
theorem read (ht : t + t = 1) (hk : k + star k = 1 + 1) :
    H = average t (raw H hH k)ᵀ := by
  have hm := (normalize H hH k t ht hk).matrix
  rw [one_mul] at hm
  let d₀ : (ι → R[ε]) →ₗ[R[ε]] (ι → R[ε]) := 0
  have same (i : ι) : Same d₀ ((F H).X i) ((F H).X i) := ⟨0, 0, by simp⟩
  apply Matrix.ext
  intro j i
  have eq := ((F H).read (B H hH k) (inl t) (d₀ := d₀) (by simp [d₀])
    (fun _ => rfl) (fun _ => rfl) (same i) (same j)).2
  rw [hm] at eq
  exact eq

end Variation

abbrev R := ℚ[ε]
def u : R := ε
def k : R := 1 + u
def half : R := inl (1/2 : ℚ)

lemma twice : half + half = 1 := by
  apply TrivSqZeroExt.ext
  · exact add_halves (1 : ℚ)
  · simp [half]

lemma sum_k : k + star k = 1 + 1 := by
  simp [k, u, Pairing.star_eps, add_assoc, add_left_comm, add_comm]

/-- The two off-diagonal entries are 1 + u and 1 − u. -/
def H : Matrix Bool Bool R := .of fun i j =>
  if i = j then 0 else if i then 1 - u else 1 + u

theorem hermitian : Hᴴ = H := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [H, u, Pairing.star_eps, sub_eq_add_neg]

/-- The normalized differential and both starting blocks are actual
matrices on the free rank-two module over the iterated dual numbers. -/
theorem normalized :
    let C := B H hermitian k
    Normalize.Normalized (I R) (inl half) ((F H).A C) ((F H).Q C) (M H) 1
      ((F H).matrix C (inl half)) :=
  normalize H hermitian k half twice sum_k

/-- Extract the outer ε coefficient of the actual normalized differential. -/
theorem coefficient :
    ((F H).matrix (B H hermitian k) (inl half)).map TrivSqZeroExt.snd = H := by
  rw [normalized.matrix, one_mul]
  rfl

def T := raw H hermitian k

theorem values : T false true = 1 ∧ T true false = 1 + (u + u) := by
  unfold T
  rw [raw_entry, raw_entry]
  constructor <;> apply TrivSqZeroExt.ext <;>
    simp [DualNumber.snd_mul, k, H, u]

theorem raw_conventions :
    Tᵀ = k • H ∧ Tᵀ ≠ T ∧ Tᵀ ≠ Tᴴ ∧ T ≠ Tᴴ := by
  have ne : (1 + (u + u) : R) ≠ 1 := by
    intro h
    have e := congrArg TrivSqZeroExt.snd h
    simp [u] at e
  refine ⟨Matrix.ext (fun i j => raw_entry H hermitian k j i), ?_, ?_, ?_⟩
  · intro h
    have e := congrArg (fun A => A false true) h
    simp [values.1, values.2, ne] at e
  · intro h
    have e := congrArg (fun A => (A false true).snd) h
    simp [values.2, u] at e
    norm_num at e
  · intro h
    have e := congrArg (fun A => A true false) h
    simp [values.1, values.2, ne] at e

/-- Ordinary transpose is essential even after Hermitian averaging.
The identity and adjoint conventions both reverse the coefficient of u. -/
theorem transpose_test :
    H = average half Tᵀ ∧ H ≠ average half T ∧ H ≠ average half Tᴴ := by
  have good : H = average half Tᵀ := read H hermitian k half twice sum_k
  have flip : average half T = Hᵀ := by
    rw [good]
    apply Matrix.ext
    intro i j
    rfl
  have bad : H ≠ average half T := by
    rw [flip]
    intro h
    have e := congrArg (fun A => (A false true).snd) h
    simp [H, u] at e
    norm_num at e
  refine ⟨good, bad, ?_⟩
  rw [average, conjTranspose_conjTranspose, add_comm]
  exact bad

end Selmer.MatrixWitness

#print axioms Selmer.MatrixWitness.normalized
#print axioms Selmer.MatrixWitness.coefficient
#print axioms Selmer.MatrixWitness.values
#print axioms Selmer.MatrixWitness.raw_conventions
#print axioms Selmer.MatrixWitness.transpose_test
