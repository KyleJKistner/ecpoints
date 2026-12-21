import Selmer.Pairing
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Maps

/-!
# Dual bases for a two-term minimal model

We start with a finite square differential, the two *unprojected* pairing
blocks, and the chain identity in the convention of `Selmer.Pairing`.
The degree-one basis stays fixed. In degree two the new coordinates of a
vector are given by the skew-projected block times the old coordinates.

The arithmetic constructions of the model and of its residually perfect
pairing are inputs. The coefficient maps below need not be flat or surjective.
-/

set_option autoImplicit false

noncomputable section

namespace Selmer.Normalize

open Matrix Selmer.Pairing

variable {R S ι : Type*} [CommRing R] [CommRing S]

section Filtration

/-- Reduction to zero is entrywise ideal membership. -/
lemma zero_mod_iff {I : Ideal R} {X : Matrix ι ι R} :
    X.map (Ideal.Quotient.mk I) = 0 ↔ ∀ i j, X i j ∈ I := by
  simp only [← Matrix.ext_iff, Matrix.map_apply, Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem]

variable [Fintype ι]

lemma mul_zero_mod {I J : Ideal R} {X Y : Matrix ι ι R}
    (hX : X.map (Ideal.Quotient.mk I) = 0)
    (hY : Y.map (Ideal.Quotient.mk J) = 0) :
    (X * Y).map (Ideal.Quotient.mk (I * J)) = 0 := by
  apply zero_mod_iff.mpr
  intro i j
  rw [Matrix.mul_apply]
  exact (I * J).sum_mem fun k _ =>
    Ideal.mul_mem_mul (zero_mod_iff.mp hX i k) (zero_mod_iff.mp hY k j)

variable [DecidableEq ι]

lemma pow_zero_mod {I : Ideal R} {X : Matrix ι ι R}
    (hX : X.map (Ideal.Quotient.mk I) = 0) (n : ℕ) :
    (X ^ n).map (Ideal.Quotient.mk (I ^ n)) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top]
    exact zero_mod_iff.mpr fun _ _ => Submodule.mem_top
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_zero_mod ih hX

/-- The finite geometric series furnishes both inverses, also over a
noncommutative matrix ring. -/
private lemma geom {T : Type*} [Ring T] (X : T) (n : ℕ) :
    let V := ∑ i ∈ Finset.range n, X ^ i
    (1 - X) * V = 1 - X ^ n ∧ V * (1 - X) = 1 - X ^ n := by
  dsimp only
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, add_mul, ih.1, ih.2, sub_mul, mul_sub,
      one_mul, mul_one, sub_add_sub_cancel, sub_add_sub_cancel, ← pow_succ', ← pow_succ]
    exact ⟨rfl, rfl⟩

private lemma unit_of_error_pow {T : Type*} [Ring T] {P : T} {k : ℕ}
    (h : (1 - P) ^ k = 0) : IsUnit P := by
  have hg := geom (1 - P) k
  dsimp only at hg
  rw [h, sub_zero, sub_sub_cancel] at hg
  exact ⟨⟨P, _, hg.1, hg.2⟩, rfl⟩

omit [Fintype ι] in
private lemma error_zero_mod {I : Ideal R} {P : Matrix ι ι R}
    (hP : P.map (Ideal.Quotient.mk I) = 1) :
    (1 - P).map (Ideal.Quotient.mk I) = 0 := by
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), hP, sub_self]

/-- A matrix reducing to the identity modulo a nilpotent ideal is a unit. -/
lemma unit_of_one_mod {I : Ideal R} {k : ℕ} (hI : I ^ k = ⊥)
    {P : Matrix ι ι R} (hP : P.map (Ideal.Quotient.mk I) = 1) : IsUnit P := by
  have h := zero_mod_iff.mp (pow_zero_mod (error_zero_mod hP) k)
  rw [hI] at h
  apply unit_of_error_pow (k := k)
  exact Matrix.ext fun i j => Ideal.mem_bot.mp (h i j)

/-- Even for a non-nilpotent ideal this change is invertible at every finite order. -/
lemma unit_mod_pow {I : Ideal R} {P : Matrix ι ι R}
    (hP : P.map (Ideal.Quotient.mk I) = 1) (k : ℕ) :
    IsUnit (P.map (Ideal.Quotient.mk (I ^ k))) := by
  have h := pow_zero_mod (error_zero_mod hP) k
  let f := (Ideal.Quotient.mk (I ^ k)).mapMatrix (m := ι)
  change f ((1 - P) ^ k) = 0 at h
  rw [map_pow, map_sub, map_one] at h
  exact unit_of_error_pow h

/-- Residual invertibility suffices. Lift a residual inverse entrywise and
correct the left and right products separately before identifying the inverses. -/
theorem unit_of_residual {I : Ideal R} {k : ℕ} (hI : I ^ k = ⊥)
    {P : Matrix ι ι R} (hP : IsUnit (P.map (Ideal.Quotient.mk I))) : IsUnit P := by
  obtain ⟨u, hu⟩ := hP
  choose v hv using fun i j =>
    Ideal.Quotient.mk_surjective ((↑u⁻¹ : Matrix ι ι (R ⧸ I)) i j)
  let V := Matrix.of v
  have hv' : V.map (Ideal.Quotient.mk I) = ↑u⁻¹ := Matrix.ext hv
  have hL : IsUnit (V * P) := unit_of_one_mod hI (by
    rw [Matrix.map_mul, hv', ← hu, Units.inv_mul])
  have hR : IsUnit (P * V) := unit_of_one_mod hI (by
    rw [Matrix.map_mul, hv', ← hu, Units.mul_inv])
  obtain ⟨L, hL⟩ := hL.exists_left_inv
  obtain ⟨W, hR⟩ := hR.exists_right_inv
  rw [← mul_assoc] at hL
  rw [mul_assoc] at hR
  rw [left_inv_eq_right_inv hL hR] at hL
  exact ⟨⟨P, V * W, hR, hL⟩, rfl⟩

end Filtration

variable [Fintype ι]

section Cohomology

/-- The differential on column vectors. -/
def differential (D : Matrix ι ι R) : (ι → R) →ₗ[R] (ι → R) where
  toFun := D.mulVec
  map_add' := D.mulVec_add
  map_smul' := D.mulVec_smul

abbrev Coker (D : Matrix ι ι R) := (ι → R) ⧸ LinearMap.range (differential D)

/-- Coordinatewise coefficient change. -/
def mapVector (f : R →+* S) : (ι → R) →ₛₗ[f] (ι → S) where
  toFun x := f ∘ x
  map_add' x y := funext fun i => map_add f (x i) (y i)
  map_smul' r x := funext fun i => map_mul f r (x i)

/-- The map induced on cokernels by coefficient change. An explicit target
matrix avoids transporting quotient classes across matrix equalities. -/
def mapCoker (f : R →+* S) {D : Matrix ι ι R} {E : Matrix ι ι S}
    (h : D.map f = E) : Coker D →ₛₗ[f] Coker E :=
  Submodule.mapQ _ _ (mapVector f) (by
    subst E
    rintro _ ⟨x, rfl⟩
    exact ⟨f ∘ x, (funext (f.map_mulVec D x)).symm⟩)

variable [DecidableEq ι] {P : Matrix ι ι R}

/-- Old degree-two coordinates of vectors in the new basis. -/
def inverse (hP : IsUnit P) : Matrix ι ι R := ↑hP.unit⁻¹

@[simp] lemma mul_inverse (hP : IsUnit P) : P * inverse hP = 1 := hP.unit.mul_inv

@[simp] lemma inverse_mul (hP : IsUnit P) : inverse hP * P = 1 := hP.unit.inv_mul

/-- The degree-two isomorphism sends old coordinates to new coordinates. -/
def change (hP : IsUnit P) : (ι → R) ≃ₗ[R] (ι → R) where
  __ := differential P
  invFun := (inverse hP).mulVec
  left_inv x := by
    change inverse hP *ᵥ P *ᵥ x = x
    rw [Matrix.mulVec_mulVec, inverse_mul, Matrix.one_mulVec]
  right_inv x := by
    change P *ᵥ inverse hP *ᵥ x = x
    rw [Matrix.mulVec_mulVec, mul_inverse, Matrix.one_mulVec]

lemma kernel_eq (hP : IsUnit P) (D : Matrix ι ι R) :
    LinearMap.ker (differential (P * D)) = LinearMap.ker (differential D) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change (P * D) *ᵥ x = 0 ↔ D *ᵥ x = 0
  rw [← Matrix.mulVec_mulVec]
  exact (change hP).map_eq_zero_iff

/-- Comparison of actual quotient modules, induced by `P` on representatives. -/
def cokerEquiv (hP : IsUnit P) (D : Matrix ι ι R) :
    Coker D ≃ₗ[R] Coker (P * D) :=
  Submodule.Quotient.equiv _ _ (change hP) (by
    change Submodule.map (differential P) (LinearMap.range (differential D)) = _
    rw [← LinearMap.range_comp]
    apply congrArg LinearMap.range
    apply LinearMap.ext
    exact fun x => Matrix.mulVec_mulVec x P D)

@[simp] theorem cokerEquiv_apply (hP : IsUnit P) (D : Matrix ι ι R) (x : ι → R) :
    cokerEquiv hP D (Submodule.Quotient.mk x) = Submodule.Quotient.mk (P *ᵥ x) := rfl

/-- Naturality of the cokernel isomorphism, even for nonflat coefficient
changes. Both routes carry the class of `x` to the class of `f ∘ (P *ᵥ x)`. -/
theorem cokerEquiv_natural (f : R →+* S) (hP : IsUnit P) {D : Matrix ι ι R}
    (x : Coker D) :
    mapCoker f (show (P * D).map f = P.map f * D.map f from Matrix.map_mul)
        (cokerEquiv hP D x) =
      cokerEquiv (P := P.map f) (hP.map f.mapMatrix) (D.map f) (mapCoker f rfl x) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (differential D)) x
  exact congrArg (Submodule.Quotient.mk (p := LinearMap.range (differential (P.map f * D.map f))))
    (funext (f.map_mulVec P v))

end Cohomology

variable [DecidableEq ι]

/-- The same inverse change specializes along any coefficient map. -/
theorem map_inverse (f : R →+* S) {P : Matrix ι ι R} (hP : IsUnit P) :
    (inverse hP).map f = inverse (P := P.map f) (hP.map f.mapMatrix) := by
  apply left_inv_eq_right_inv _ (mul_inverse _)
  rw [← Matrix.map_mul, inverse_mul, Matrix.map_one _ (map_zero _) (map_one _)]

section DualBases

variable [StarRing R] {I : Ideal R} {t : R} {A Q D : Matrix ι ι R}

/-- Normalization of both pairing blocks, with the comparison in degrees
one and two. The original pairing blocks in the new bases are `A * V`
and `Vᴴ * Q`, where `V = inverse unit`. -/
structure Normalized (I : Ideal R) (t : R) (A Q D P M : Matrix ι ι R) : Prop where
  projected : P = projection t A Q
  unit : IsUnit P
  matrix : M = P * D
  chain : (A * inverse unit) * M = Mᴴ * ((inverse unit)ᴴ * Q)
  dual : projection t (A * inverse unit) ((inverse unit)ᴴ * Q) = 1
  reverse : projection t ((inverse unit)ᴴ * Q) (A * inverse unit) = -1
  skew : Mᴴ = -M
  minimal : M.map (Ideal.Quotient.mk I) = 0
  kernel : LinearMap.ker (differential M) = LinearMap.ker (differential D)
  cokernel : Nonempty (Coker D ≃ₗ[R] Coker M)

private lemma normalize_of_unit (ht : t + t = 1) (hchain : A * D = Dᴴ * Q)
    (hu : IsUnit (projection t A Q)) (hmin : D.map (Ideal.Quotient.mk I) = 0) :
    let P := projection t A Q
    Normalized I t A Q D P (P * D) := by
  let P := projection t A Q
  let V := inverse hu
  have hVP : V * P = 1 := inverse_mul hu
  have hPV : P * V = 1 := mul_inverse hu
  have hc : (A * V) * (P * D) = (P * D)ᴴ * (Vᴴ * Q) := by
    rw [mul_assoc, ← mul_assoc V, hVP, one_mul, hchain, Matrix.conjTranspose_mul,
      mul_assoc, ← mul_assoc Pᴴ, ← Matrix.conjTranspose_mul, hVP,
      Matrix.conjTranspose_one, one_mul]
  have hd : projection t (A * V) (Vᴴ * Q) = 1 := by
    rw [projection, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← sub_mul, ← Matrix.smul_mul]
    exact hPV
  refine ⟨rfl, hu, rfl, hc, hd, ?_, skew_of_chain ht hc hd, ?_,
    kernel_eq hu D, ⟨cokerEquiv hu D⟩⟩
  · have h := congrArg Matrix.conjTranspose hd
    rw [projection, Matrix.conjTranspose_smul, star_half ht, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one] at h
    rw [projection, ← neg_sub (A * V)ᴴ (Vᴴ * Q), smul_neg, h]
  · rw [Matrix.map_mul, hmin, mul_zero]

/-- The algebraic dual-basis step of Lemma 1.3 and Appendix A.3.
Here `k` witnesses nilpotence of `I`, `t` is a half, and residual
perfectness is imposed only on the reduction of the projected block. -/
theorem normalize {k : ℕ} (ht : t + t = 1) (hchain : A * D = Dᴴ * Q)
    (hI : I ^ k = ⊥)
    (hres : IsUnit ((projection t A Q).map (Ideal.Quotient.mk I)))
    (hmin : D.map (Ideal.Quotient.mk I) = 0) :
    let P := projection t A Q
    Normalized I t A Q D P (P * D) :=
  normalize_of_unit ht hchain (unit_of_residual hI hres) hmin

variable [StarRing S]

omit [Fintype ι] [DecidableEq ι] in
lemma map_projection (f : R →+* S) (hstar : ∀ x, f (star x) = star (f x)) :
    (projection t A Q).map f = projection (f t) (A.map f) (Q.map f) := by
  ext i j
  simp [projection, hstar]

/-- Specialization of the same normalized matrix along any map respecting
the involutions. Minimality is relative to the extended ideal `I.map f`.
The cokernel comparison after specialization is over the target ring. -/
theorem normalize_map {k : ℕ} (ht : t + t = 1) (hchain : A * D = Dᴴ * Q)
    (hI : I ^ k = ⊥)
    (hres : IsUnit ((projection t A Q).map (Ideal.Quotient.mk I)))
    (hmin : D.map (Ideal.Quotient.mk I) = 0)
    (f : R →+* S) (hstar : ∀ x, f (star x) = star (f x)) :
    let P := projection t A Q
    let M := P * D
    Normalized (I.map f) (f t) (A.map f) (Q.map f) (D.map f) (P.map f) (M.map f) := by
  have hc := congrArg (fun X => Matrix.map X f) hchain
  dsimp only at hc
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.conjTranspose_map _ hstar] at hc
  have hu : IsUnit ((projection t A Q).map f) :=
    (unit_of_residual hI hres).map f.mapMatrix
  dsimp only
  rw [Matrix.map_mul, map_projection f hstar]
  rw [map_projection f hstar] at hu
  apply normalize_of_unit (by rw [← map_add, ht, map_one]) hc hu
  exact zero_mod_iff.mpr fun i j => Ideal.mem_map_of_mem f (zero_mod_iff.mp hmin i j)

end DualBases

section Comparison

variable {I : Ideal R} {M M' P Q : Matrix ι ι R} {n : ℕ}

/-- Independence of the leading term. Only the source differential is
assumed to vanish below order `n`. Neither global invertibility of the
comparison matrices nor nilpotence of the ideal is needed. -/
theorem leading_eq (hchain : M' * P = Q * M)
    (hP : P.map (Ideal.Quotient.mk I) = 1)
    (hQ : Q.map (Ideal.Quotient.mk I) = 1)
    (hM : M.map (Ideal.Quotient.mk (I ^ n)) = 0) :
    M'.map (Ideal.Quotient.mk (I ^ (n + 1))) = M.map (Ideal.Quotient.mk (I ^ (n + 1))) := by
  have hr := mul_zero_mod hM (error_zero_mod hP)
  have hl := mul_zero_mod (error_zero_mod hQ) hM
  rw [← pow_succ] at hr
  rw [← pow_succ'] at hl
  have he : (M' - M) * P = M * (1 - P) - (1 - Q) * M := by
    rw [sub_mul, hchain, mul_sub, mul_one, sub_mul, one_mul, sub_sub_sub_cancel_left]
  apply (unit_mod_pow hP (n + 1)).mul_right_cancel
  rw [← sub_eq_zero, ← sub_mul, ← Matrix.map_sub _ (map_sub _), ← Matrix.map_mul,
    he, Matrix.map_sub _ (map_sub _), hr, hl, sub_self]

/-- With dual bases, residual preservation of the pairing supplies the
degree-two identity from the degree-one identity. The isometry is needed
only modulo the ideal. -/
theorem leading_eq_of_isometry [StarRing R] (hstar : ∀ x ∈ I, star x ∈ I)
    (hchain : M' * P = Q * M) (hP : P.map (Ideal.Quotient.mk I) = 1)
    (hpair : (Pᴴ * Q).map (Ideal.Quotient.mk I) = 1)
    (hM : M.map (Ideal.Quotient.mk (I ^ n)) = 0) :
    M'.map (Ideal.Quotient.mk (I ^ (n + 1))) = M.map (Ideal.Quotient.mk (I ^ (n + 1))) := by
  have h : (1 - P)ᴴ.map (Ideal.Quotient.mk I) = 0 :=
    zero_mod_iff.mpr fun i j => hstar _ (zero_mod_iff.mp (error_zero_mod hP) j i)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.map_sub _ (map_sub _),
    Matrix.map_one _ (map_zero _) (map_one _), sub_eq_zero] at h
  rw [Matrix.map_mul, ← h, one_mul] at hpair
  exact leading_eq hchain hP hpair hM

end Comparison

end Selmer.Normalize

#print axioms Selmer.Normalize.normalize
#print axioms Selmer.Normalize.normalize_map
#print axioms Selmer.Normalize.cokerEquiv_natural
#print axioms Selmer.Normalize.leading_eq
#print axioms Selmer.Normalize.leading_eq_of_isometry
