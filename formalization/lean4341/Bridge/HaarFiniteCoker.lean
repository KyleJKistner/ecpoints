import Bridge.JointHaarReduction

/-!
# Cokernels after reduction in the finite Haar comparison

The reduction of the presentation matrix over a principal quotient presents
the truncated cokernel as a module over the original ring. This applies to
every precision, including zero, with no assumption on the determinant.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace ECPoints.Conductor.HaarFinite

open ECPoints.Statement
open scoped Pointwise

section Principal

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype κ]

/-- Cokernel of a matrix over the quotient ring, viewed by restriction of scalars. -/
abbrev reducedCoker {I : Ideal R} (A : Matrix ι κ (R ⧸ I)) :=
  (ι → R ⧸ I) ⧸ LinearMap.range A.mulVecLin

private def redVec (I : Ideal R) (n : Type) : (n → R) →ₗ[R] (n → R ⧸ I) :=
  (Ideal.Quotient.mkₐ R I).toLinearMap.compLeft n

private theorem redVec_surjective (I : Ideal R) (n : Type) :
    Function.Surjective (redVec I n) := by
  intro y
  choose x hx using fun i => Ideal.Quotient.mk_surjective (y i)
  exact ⟨x, funext hx⟩

private theorem ker_redVec (a : R) (n : Type) :
    LinearMap.ker (redVec (Ideal.span {a}) n) =
      Ideal.span {a} • (⊤ : Submodule R (n → R)) := by
  rw [Submodule.ideal_span_singleton_smul]
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · intro h
    have hd : ∀ i, a ∣ x i := fun i => Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun h i))
    choose y hy using hd
    exact ⟨y, Submodule.mem_top, (funext hy).symm⟩
  · rintro ⟨y, _, rfl⟩
    funext i
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (dvd_mul_right a (y i)))

private theorem map_range_mulVec (I : Ideal R) (A : Matrix ι κ R) :
    (LinearMap.range A.mulVecLin).map (redVec I ι) =
      (LinearMap.range (A.map (Ideal.Quotient.mk I)).mulVecLin).restrictScalars R := by
  have hmap (x : κ → R) :
      redVec I ι (A.mulVecLin x) = (A.map (Ideal.Quotient.mk I)).mulVecLin (redVec I κ x) :=
    funext ((Ideal.Quotient.mk I).map_mulVec A x)
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨redVec I κ x, (hmap x).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := redVec_surjective I κ z
    exact ⟨_, ⟨x, rfl⟩, hmap x⟩

/-- Reduction commutes with the cokernel of a rectangular matrix.
Both modules are compared over the original ring. -/
def cokerModEquiv (a : R) (A : Matrix ι κ R) :
    (((ι → R) ⧸ LinearMap.range A.mulVecLin) ⧸
      (Ideal.span {a} • (⊤ : Submodule R ((ι → R) ⧸ LinearMap.range A.mulVecLin)))) ≃ₗ[R]
    reducedCoker (A.map (Ideal.Quotient.mk (Ideal.span {a}))) := by
  let I := Ideal.span {a}
  let S := LinearMap.range A.mulVecLin
  let T := I • (⊤ : Submodule R (ι → R))
  let N := LinearMap.range (A.map (Ideal.Quotient.mk I)).mulVecLin
  let P := N.restrictScalars R
  let q := P.mkQ.comp (redVec I ι)
  have hq : Function.Surjective q :=
    P.mkQ_surjective.comp (redVec_surjective I ι)
  have hk : LinearMap.ker q = S ⊔ T := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, show P = S.map (redVec I ι) from
      (map_range_mulVec I A).symm, Submodule.comap_map_eq, ker_redVec a]
  refine (Submodule.quotEquivOfEq _ (T.map S.mkQ) ?_).trans
    ((Submodule.quotientQuotientEquivQuotientSup S T).trans
      ((Submodule.quotEquivOfEq _ _ hk.symm).trans
        ((q.quotKerEquivOfSurjective hq).trans (Submodule.Quotient.restrictScalarsEquiv R N))))
  rw [show T = I • (⊤ : Submodule R (ι → R)) from rfl, Submodule.map_smul'',
    Submodule.map_top, Submodule.range_mkQ]

end Principal

section Cyclotomic

variable {p : Nat.Primes} {k d : ℕ}

/-- Entrywise reduction of a matrix in the locked Haar model. -/
def reduce (m : ℕ) (U : SkewHerm p k d) :
    Matrix (Fin d) (Fin d) (CycloRing p k ⧸ Ideal.span {piPow p k m}) :=
  U.1.map (Ideal.Quotient.mk _)

/-- Explicit equivalence for the truncation in the fixed-dimension test. -/
def skewCokerModEquiv (m : ℕ) (U : SkewHerm p k d) :
    modPiPow p k m (skewCoker U) ≃ₗ[CycloRing p k] reducedCoker (reduce m U) :=
  cokerModEquiv (piPow p k m) U.1

/-- The truncated isomorphism class is constant on each reduction fiber. -/
theorem sameIsoClass_of_reduce_eq {m : ℕ} {U V : SkewHerm p k d}
    (h : reduce m U = reduce m V) :
    SameIsoClass (R := CycloRing p k)
      (modPiPow p k m (skewCoker U)) (modPiPow p k m (skewCoker V)) := by
  have e := skewCokerModEquiv m U
  rw [h] at e
  exact ⟨e.trans (skewCokerModEquiv m V).symm⟩

/-- Entrywise congruence modulo the precision ideal also suffices. -/
theorem sameIsoClass_of_entrywise_dvd {m : ℕ} {U V : SkewHerm p k d}
    (h : ∀ i j, piPow p k m ∣ U.1 i j - V.1 i j) :
    SameIsoClass (R := CycloRing p k)
      (modPiPow p k m (skewCoker U)) (modPiPow p k m (skewCoker V)) := by
  apply sameIsoClass_of_reduce_eq
  ext i j
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h i j))

end Cyclotomic

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.cokerModEquiv
#print axioms ECPoints.Conductor.HaarFinite.skewCokerModEquiv
#print axioms ECPoints.Conductor.HaarFinite.sameIsoClass_of_reduce_eq
#print axioms ECPoints.Conductor.HaarFinite.sameIsoClass_of_entrywise_dvd
