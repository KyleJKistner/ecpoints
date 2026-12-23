import MRField.Release.Selmer.Tail
import MRField.Release.Selmer.Perfect

/-!
# A minimal skew presentation on the original cochains

The pairing hypotheses concern the unprojected product on the original
complex. We first discard the residually exact tail, then use the residual
cup homotopy and left nondegeneracy to justify a degree-two basis change.
We realize that change on the contraction itself, keeping the degree-one
representatives. The cokernel computes H² after arbitrary scalar extension.
Compatibility of involutions is needed only for the specialized duality.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Presentation

open Matrix Reduction Comparison

variable {R ι P C₀ C₁ C₂ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  [AddCommGroup P] [Module R P] [AddCommGroup C₀] [Module R C₀]
  [AddCommGroup C₁] [Module R C₁] [AddCommGroup C₂] [Module R C₂]
  {C : ℕ → Type*} [∀ j, AddCommGroup (C j)] [∀ j, Module R (C j)]
  {d₀ : C₀ →ₗ[R] C₁} {d₁ : C₁ →ₗ[R] C₂} {d₂ : C₂ →ₗ[R] C 0}
  {d : ∀ j, C j →ₗ[R] C (j+1)} {f : P →ₗ[R] C 0}
  {D L : Matrix ι ι R}

/-- Apply the invertible change of degree-two coordinates to the two
chain maps of the model. All homotopies and the degree-one maps stay fixed. -/
def change (T : Tail.Model d₀ d₁ d₂ d f (action D)) (hu : IsUnit L) :
    Tail.Model d₀ d₁ d₂ d f (action (L * D)) := by
  let e := Normalize.change hu
  have hd : action (L * D) = e.toLinearMap ∘ₗ action D :=
    LinearMap.ext fun x => (Matrix.mulVec_mulVec x L D).symm
  have hi : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id :=
    LinearMap.ext e.symm_apply_apply
  exact {
    tail := T.tail
    b := T.b
    factor := T.factor
    low := {
      i₁ := T.low.i₁
      i₂ := T.low.i₂ ∘ₗ e.symm.toLinearMap
      p₁ := T.low.p₁
      p₂ := e.toLinearMap ∘ₗ T.low.p₂
      s₁ := T.low.s₁
      s₂ := T.low.s₂
      s₃ := T.low.s₃
      d₁d₀ := T.low.d₁d₀
      d₂d₁ := T.low.d₂d₁
      incl := by
        rw [hd, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ e.symm.toLinearMap,
          hi, LinearMap.id_comp, T.low.incl]
      incl_top := by rw [← LinearMap.comp_assoc, T.low.incl_top, LinearMap.zero_comp]
      proj := by rw [hd, LinearMap.comp_assoc, T.low.proj, LinearMap.comp_assoc]
      proj_bot := T.low.proj_bot
      retract₁ := T.low.retract₁
      retract₂ := by
        rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ T.low.p₂, T.low.retract₂,
          LinearMap.id_comp]
        exact LinearMap.ext e.apply_symm_apply
      homotopy₀ := T.low.homotopy₀
      homotopy₁ := T.low.homotopy₁
      homotopy₂ := by
        rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ e.symm.toLinearMap,
          hi, LinearMap.id_comp, T.low.homotopy₂]
      homotopy₃ := T.low.homotopy₃
    }
  }

/-- The two coordinates on H² are related by the specialized unit.
No flatness or involution on the target is used. -/
def specializedCoker (T : Tail.Model d₀ d₁ d₂ d f (action D)) (hu : IsUnit L)
    (S : Type*) [CommRing S] [Algebra R S] :
    Cohomology (extend S d₁) (extend S d₂) ≃ₗ[S]
      Normalize.Coker ((L * D).map (algebraMap R S)) := by
  rw [Matrix.map_mul]
  exact (T.specializedCoker S).trans (Normalize.cokerEquiv
    (P := L.map (algebraMap R S)) (hu.map (algebraMap R S).mapMatrix) _)

variable [StarRing R]

/-- Compute both pairing blocks on the changed inclusions, so duality
holds for the chain maps actually supplied by the model. -/
theorem change_blocks (T : Tail.Model d₀ d₁ d₂ d f (action D)) (B : Cups d₁)
    (hu : IsUnit L) :
    let F := Frame.ofContraction T.low
    let G := Frame.ofContraction (change T hu).low
    G.A B = F.A B * Normalize.inverse hu ∧ G.Q B = (Normalize.inverse hu)ᴴ * F.Q B := by
  let F := Frame.ofContraction T.low
  let G := Frame.ofContraction (change T hu).low
  let V := Normalize.inverse hu
  have hy (j : ι) : G.Y j = ∑ l, V l j • F.Y l := by
    change T.low.i₂ (V *ᵥ Pi.single j 1) = _
    have he : V *ᵥ Pi.single j 1 = ∑ l, V l j • (Pi.single l 1 : ι → R) := by
      rw [Matrix.mulVec_single_one]
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [he, map_sum]
    simp only [map_smul]
    rfl
  constructor
  · apply Matrix.ext
    intro j i
    change B.P.flip (F.X j) (G.Y i) = (F.A B * V) j i
    rw [hy, map_sum, Matrix.mul_apply]
    simp only [AddMonoidHom.flip_apply, Frame.A, Matrix.of_apply, B.pL, mul_comm]
  · apply Matrix.ext
    intro j i
    change B.Q (F.X i) (G.Y j) = (Vᴴ * F.Q B) j i
    rw [hy, map_sum, Matrix.mul_apply]
    simp only [Frame.Q, Matrix.of_apply, B.qR, Matrix.conjTranspose_apply]

/-- A minimal skew matrix with the specified representatives and dual
bases on the full contraction. The final field records the original
matrix and the same change of coordinates after each specialization. -/
structure IsPresentation (I : Ideal R) (t : R) (h : (ι → R) →ₗ[R] C₁) (B : Cups d₁)
    {M : Matrix ι ι R} (T : Tail.Model d₀ d₁ d₂ d f (action M)) : Prop where
  lifts : ∀ x, h x - T.low.i₁ x ∈ I • (⊤ : Submodule R C₁)
  skew : Mᴴ = -M
  minimal : M.map (Ideal.Quotient.mk I) = 0
  dual :
    let F := Frame.ofContraction T.low
    Pairing.projection t (F.A B) (F.Q B) = 1 ∧ Pairing.projection t (F.Q B) (F.A B) = -1
  cohomology : ∀ (S : Type*) [CommRing S] [Algebra R S],
    Nonempty (Cohomology (extend S d₁) (extend S d₂) ≃ₗ[S]
      Normalize.Coker (M.map (algebraMap R S)))
  comparison : ∃ D : Matrix ι ι R, ∃ U : Tail.Model d₀ d₁ d₂ d f (action D),
    T.low.i₁ = U.low.i₁ ∧ T.low.p₁ = U.low.p₁ ∧
    let F := Frame.ofContraction U.low
    let L := Pairing.projection t (F.A B) (F.Q B)
    T.low.i₂ ∘ₗ action L = U.low.i₂ ∧ T.low.p₂ = action L ∘ₗ U.low.p₂ ∧
    Normalize.Normalized I t (F.A B) (F.Q B) D L M ∧
    ∀ (S : Type*) [CommRing S] [StarRing S] (φ : R →+* S),
      (∀ x, φ (star x) = star (φ x)) →
      Normalize.Normalized (I.map φ) (φ t) ((F.A B).map φ) ((F.Q B).map φ)
        (D.map φ) (L.map φ) (M.map φ)

variable {I : Ideal R} [I.IsMaximal] [StarRing (R ⧸ I)] {n : ℕ} {t : R}

/-- Apply residual duality on the original complex to a minimal model.
The truncated differential has exactly the same kernel as d₂. -/
theorem residual_unit (T : Tail.Model d₀ d₁ d₂ d f (action D)) (B : Cups d₁)
    (cup : ResidualCup I d₂ B)
    (hstar : ∀ x, Ideal.Quotient.mk I (star x) = star (Ideal.Quotient.mk I x))
    (ht : t + t = 1) (hm : D.map (Ideal.Quotient.mk I) = 0)
    (boundary : ∀ y, d₂ y = 0 → ∀ z, B.P y (d₀ z) ∈ I)
    (radical : ∀ y, d₂ y = 0 →
      (∀ x, d₁ x ∈ I • (⊤ : Submodule R C₂) → B.P y x ∈ I) →
      ∃ z, y - d₁ z ∈ I • (⊤ : Submodule R C₂)) :
    let F := Frame.ofContraction T.low
    IsUnit ((Pairing.projection t (F.A B) (F.Q B)).map (Ideal.Quotient.mk I)) := by
  have hs (s : R) (h : s ∈ I) : star s ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hstar, Ideal.Quotient.eq_zero_iff_mem.mpr h, star_zero]
  have closed (y : C₂) (hy : T.b y = 0) : d₂ y = 0 := by
    rw [← LinearMap.mem_ker, T.ker_eq]
    exact hy
  dsimp only
  rw [Frame.projection_eq_unprojected (Frame.ofContraction T.low) cup hstar ht hm
    (fun i => LinearMap.congr_fun T.incl_top (Pi.single i 1))]
  exact Frame.unit_of_nondegenerate T.low B hs hm
    (fun y hy => boundary y (closed y hy)) (fun y hy => radical y (closed y hy))

variable {U : Type*} [AddCommGroup U] [Module R U]
  {h : (ι → R) →ₗ[R] C₁} {k : (ι → R) →ₗ[R] C₂}
  {u : U →ₗ[R] C₁} {v : P →ₗ[R] C₂}

/-- Starting with a square residual splitting, exactness from degree
three on, and residual cup duality, construct one skew-Hermitian matrix.
Its model lifts the prescribed degree-one classes, and its specializations
present H² of the specialized original complex, including nonflat changes.
Neither a pairing matrix nor a contraction is assumed. -/
theorem minimal_skew [Module.Projective R C₁] [Module.Projective R C₂]
    [∀ j, Module.Projective R (C j)]
    (hI : I ^ n = 0) (z₁ : d₁ ∘ₗ d₀ = 0) (z₂ : d₂ ∘ₗ d₁ = 0)
    (z₃ : d 0 ∘ₗ d₂ = 0) (zz : ∀ j, d (j+1) ∘ₗ d j = 0)
    (low : Tail.LowDegrees I d₀ d₁ d₂ h u k v)
    (he : Tail.ExactMod I d₂ (d 0)) (hh : ∀ j, Tail.ExactMod I (d j) (d (j+1)))
    (B : Cups d₁) (cup : ResidualCup I d₂ B)
    (hstar : ∀ x, Ideal.Quotient.mk I (star x) = star (Ideal.Quotient.mk I x))
    (ht : t + t = 1)
    (boundary : ∀ y, d₂ y = 0 → ∀ z, B.P y (d₀ z) ∈ I)
    (radical : ∀ y, d₂ y = 0 →
      (∀ x, d₁ x ∈ I • (⊤ : Submodule R C₂) → B.P y x ∈ I) →
      ∃ z, y - d₁ z ∈ I • (⊤ : Submodule R C₂)) :
    ∃ M : Matrix ι ι R, ∃ T : Tail.Model d₀ d₁ d₂ d (d₂ ∘ₗ v) (action M),
      IsPresentation I t h B T := by
  obtain ⟨D, hm, T, hi⟩ := Tail.minimal_matrix hI z₁ z₂ z₃ zz low he hh
  let F := Frame.ofContraction T.low
  have hu := residual_unit T B cup hstar ht hm boundary radical
  have hnil : I ^ n = ⊥ := hI
  have N := F.normalized B ht hnil hu hm
  refine ⟨F.matrix B t, change T N.unit, hi, N.skew, N.minimal, ?_, ?_, ?_⟩
  · obtain ⟨hA,hQ⟩ := change_blocks T B N.unit
    dsimp only
    erw [hA, hQ]
    exact ⟨N.dual, N.reverse⟩
  · intro S _ _
    exact ⟨specializedCoker T N.unit S⟩
  · refine ⟨D, T, rfl, rfl, ?_, rfl, N, ?_⟩
    · exact LinearMap.ext fun x => congrArg T.low.i₂ ((Normalize.change N.unit).symm_apply_apply x)
    · intro S _ _ φ hφ
      exact Normalize.normalize_map ht (F.chain B) hnil hu hm φ hφ

end Selmer.Presentation

#print axioms Selmer.Presentation.change
#print axioms Selmer.Presentation.specializedCoker
#print axioms Selmer.Presentation.change_blocks
#print axioms Selmer.Presentation.residual_unit
#print axioms Selmer.Presentation.minimal_skew
