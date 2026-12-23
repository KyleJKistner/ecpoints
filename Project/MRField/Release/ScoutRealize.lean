import MRField.Release.MRScout.Adjoint
import MRField.Release.ScoutCommutant
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.MixedTate.AV.HomDesc
import OAI.NumberTheory.Transcendence.MumfordTate.G.Tests

/-!
# Realizing the rational generators of the Galois commutant

A framed homology system with arithmetic comparison suffices.
The period map need not be injective over the complex numbers.
The two image equalities are at the Betti and de Rham rational structures.
No surjectivity over the complex numbers is needed for this implication.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6800
namespace MRScout.Realize
open AlgebraicGeometry CategoryTheory Matrix OAI.NumberTheory.Transcendence Groups RSys MumfordTate Arith.Local
open scoped OAI.NumberTheory.Transcendence.MumfordTate

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
    {X : Sys K n} {G : AGp (Sp K)} {q : (Sp K).pt ℂ}
    {M : MHS n} {π : (n → ℂ) →ₗ[ℂ] G.Lie q}

/-- The Hodge kernel and two rational images of a Betti projection.
Use the homological convention, so the kernel is F⁰. -/
structure Chart (X : Sys K n) (G : AGp (Sp K)) (q : (Sp K).pt ℂ)
    (M : MHS n) (π : (n → ℂ) →ₗ[ℂ] G.Lie q) : Prop where
  mhs : X.HasMHS RI.hod M
  filtration : M.F 0 = LinearMap.ker π
  betti (x) : x ∈ G.latticeQ q ↔ ∃ a : n → ℚ, π (algebraMap ℚ ℂ ∘ a) = x
  deRham (x) : (∃ y, G.extend q y = x) ↔
    ∃ a : n → K, π ((X.P⁻¹).val *ᵥ (algebraMap K ℂ ∘ a)) = x

theorem conjugate_vec (B : Matrix n n ℂ) (x : n → ℂ) :
    B *ᵥ ((X.P⁻¹).val *ᵥ x) = (X.P⁻¹).val *ᵥ (X.dR X B *ᵥ x) := by
  rw [dR, mulVec_mulVec, mulVec_mulVec, ← mul_assoc, ← mul_assoc,
    Units.inv_mul, one_mul]

theorem descends (h : Chart X G q M π)
    {B : Matrix n n ℂ} (hb : X.IsHom X B) :
    ∃ L : G.Lie q →ₗ[ℂ] G.Lie q,
      (∀ v, L (π v) = π (B *ᵥ v)) ∧
      (∀ v ∈ G.latticeQ q, L v ∈ G.latticeQ q) ∧
      (∀ x, ∃ y, L (G.extend q x) = G.extend q y) := by
  have stable := (hb.toMHS h.mhs h.mhs).map_F 0
  rw [h.filtration] at stable
  obtain ⟨L,e⟩ := Adjoint.factor π (π.comp B.mulVecLin)
    (fun v hv => stable ⟨v,hv,rfl⟩)
  have hv (v) : L (π v) = π (B *ᵥ v) := LinearMap.congr_fun e v
  refine ⟨L,hv,?_,?_⟩
  · intro v hv'
    obtain ⟨a,rfl⟩ := (h.betti v).mp hv'
    obtain ⟨R,er⟩ := isRationalPoint_matrix_iff_range.mp hb.rat
    refine (h.betti _).mpr ⟨R *ᵥ a,?_⟩
    rw [hv, ← er]
    exact congrArg π (funext ((algebraMap ℚ ℂ).map_mulVec R a))
  · intro x
    obtain ⟨a,he⟩ := (h.deRham _).mp ⟨x,rfl⟩
    obtain ⟨D,ed⟩ := isRationalPoint_matrix_iff_range.mp hb.rat_dR
    suffices hy : ∃ y, G.extend q y = L (G.extend q x) by
      exact ⟨hy.choose,hy.choose_spec.symm⟩
    refine (h.deRham _).mpr ⟨D *ᵥ a,?_⟩
    rw [← he, hv, conjugate_vec (X := X), ← ed]
    exact congrArg (fun y => π ((X.P⁻¹).val *ᵥ y)) (funext ((algebraMap K ℂ).map_mulVec D a))

variable [AGp.ExpTheory] [AGp.HomTheory]

theorem geometric (hg : G.AbVar) (h : Chart X G q M π)
    {B : Matrix n n ℂ} (hb : X.IsHom X B) :
    ∃ d : ℕ, 0 < d ∧ ∃ f : G ⟶ G, ∀ v, f.d q (π v) = d • π (B *ᵥ v) := by
  obtain ⟨L,hL,hl,he⟩ := descends h hb
  obtain ⟨d,hd,f,hf⟩ := AGp.hom_nsmul_of_ratLie hg hg L hl he
  exact ⟨d,hd,f,fun v => by rw [hf,LinearMap.smul_apply,hL]⟩

theorem geometric_span (hc : X.ArithmeticComparison) (hg : G.AbVar) (h : Chart X G q M π)
    (ℓ : Nat.Primes) {k : Type} [Field k] [CharZero k]
    (j : ℚ_[ℓ] →+* k) (i : k →+* ℂ) (compat : ∀ x, i (j x) = stdEmb ℓ x)
    (A : Matrix n n k)
    (test : ∀ σ, A * (X.rhoAdic ℓ σ).val.map j = (X.rhoAdic ℓ σ).val.map j * A) :
    A ∈ Submodule.span k {T | ∃ R : Matrix n n ℚ, T = R.map (algebraMap ℚ k) ∧
      ∃ d : ℕ, 0 < d ∧ ∃ f : G ⟶ G, ∀ v,
        f.d q (π v) = d • π ((R.map (algebraMap ℚ ℂ)) *ᵥ v)} := by
  refine Submodule.span_mono ?_ (Commutant.span hc ℓ j i compat A test)
  rintro T ⟨R,hR,rfl⟩
  exact ⟨R,rfl,geometric hg h hR⟩

end MRScout.Realize
#print axioms MRScout.Realize.conjugate_vec
#print axioms MRScout.Realize.descends
#print axioms MRScout.Realize.geometric
#print axioms MRScout.Realize.geometric_span
