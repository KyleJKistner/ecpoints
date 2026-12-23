import MRField.Release.Selmer.EquationSix
import MRField.Release.Selmer.Perfect

/-!
# Prescribing the matrix in an independently chosen residual basis

The old lifts need only agree with the fixed model in residual cohomology.
We transport along the projections of the lifts, compute in this new basis,
and remove the change for a target killed by the maximal ideal.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Transport
open Comparison Matrix Reduction
open scoped Selmer.Pairing

variable {E ι C₀ C₁ C₂ C₃ : Type*} [CommRing E]
  [AddCommGroup C₀] [AddCommGroup C₁] [AddCommGroup C₂] [AddCommGroup C₃]
  [Module E C₀] [Module E C₁] [Module E C₂] [Module E C₃]
  [Fintype ι] [DecidableEq ι]
  {d₀ : C₀ →ₗ[E] C₁} {D : C₁ →ₗ[E] C₂} {d₂ : C₂ →ₗ[E] C₃}
  {N P : Matrix ι ι E} (T : Contraction d₀ D d₂ (action N))

/-- Change degree one only, before choosing dual degree-two coordinates. -/
def replace (hP : IsUnit P) : Contraction d₀ D d₂ (action (N * P)) where
  i₁ := T.i₁ ∘ₗ action P
  i₂ := T.i₂
  p₁ := action (Normalize.inverse hP) ∘ₗ T.p₁
  p₂ := T.p₂
  s₁ := T.s₁
  s₂ := T.s₂
  s₃ := T.s₃
  d₁d₀ := T.d₁d₀
  d₂d₁ := T.d₂d₁
  incl := by
    apply LinearMap.ext
    intro x
    change D (T.i₁ (P *ᵥ x)) = T.i₂ ((N * P) *ᵥ x)
    rw [← Matrix.mulVec_mulVec]
    exact LinearMap.congr_fun T.incl _
  incl_top := T.incl_top
  proj := by
    rw [T.proj]
    apply LinearMap.ext
    intro x
    change N *ᵥ T.p₁ x = (N * P) *ᵥ (Normalize.inverse hP *ᵥ T.p₁ x)
    rw [Matrix.mulVec_mulVec, mul_assoc, Normalize.mul_inverse, mul_one]
  proj_bot := by rw [LinearMap.comp_assoc, T.proj_bot, LinearMap.comp_zero]
  retract₁ := by
    apply LinearMap.ext
    intro x
    change Normalize.inverse hP *ᵥ T.p₁ (T.i₁ (P *ᵥ x)) = x
    rw [show T.p₁ (T.i₁ (P *ᵥ x)) = P *ᵥ x from LinearMap.congr_fun T.retract₁ _,
      Matrix.mulVec_mulVec, Normalize.inverse_mul, Matrix.one_mulVec]
  retract₂ := T.retract₂
  homotopy₀ := T.homotopy₀
  homotopy₁ := by
    have h : (T.i₁ ∘ₗ action P) ∘ₗ (action (Normalize.inverse hP) ∘ₗ T.p₁) =
        T.i₁ ∘ₗ T.p₁ := by
      apply LinearMap.ext
      intro x
      change T.i₁ (P *ᵥ (Normalize.inverse hP *ᵥ T.p₁ x)) = T.i₁ (T.p₁ x)
      rw [Matrix.mulVec_mulVec, Normalize.mul_inverse, Matrix.one_mulVec]
    rw [h]
    exact T.homotopy₁
  homotopy₂ := T.homotopy₂
  homotopy₃ := T.homotopy₃

def coords (a : ι → C₁) : Matrix ι ι E := Matrix.of fun j i => T.p₁ (a i) j


variable {I : Ideal E} {n : ℕ}

/-- Agreement up to boundaries only in the residue field. -/
def Aligned (I : Ideal E) (a : ι → C₁) : Prop :=
  ∀ i, ∃ v, a i - (T.i₁ (Pi.single i 1) + d₀ v) ∈ I • (⊤ : Submodule E C₁)

theorem coords_id {a : ι → C₁} (ha : Aligned T I a) :
    (coords T a).map (Ideal.Quotient.mk I) = 1 := by
  have h : (coords T a - 1).map (Ideal.Quotient.mk I) = 0 := by
    apply Normalize.zero_mod_iff.mpr
    intro j i
    obtain ⟨v,hv⟩ := ha i
    have hm := map_filtration (LinearMap.proj j : (ι → E) →ₗ[E] E) (map_filtration T.p₁ hv)
    change T.p₁ (a i - (T.i₁ (Pi.single i 1) + d₀ v)) j ∈ I * (⊤ : Ideal E) at hm
    rw [Ideal.mul_top, map_sub, map_add,
      show T.p₁ (T.i₁ (Pi.single i 1)) = Pi.single i 1 from LinearMap.congr_fun T.retract₁ _,
      show T.p₁ (d₀ v) = 0 from LinearMap.congr_fun T.proj_bot _, add_zero] at hm
    simpa [coords, Matrix.one_apply, Pi.single_apply, eq_comm] using hm
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)] at h
  exact sub_eq_zero.mp h

theorem replace_X (hP : IsUnit P) (i : ι) :
    (Frame.ofContraction (replace T hP)).X i =
    ∑ j, P j i • (Frame.ofContraction T).X j := by
  have expand (v : ι → E) : v = ∑ j, v j • (Pi.single j 1 : ι → E) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  change T.i₁ (P *ᵥ Pi.single i 1) = ∑ j, P j i • T.i₁ (Pi.single j 1)
  rw [expand (P *ᵥ _), map_sum]
  simp [Matrix.mulVec_single_one]


variable [StarRing E]

theorem matrix_replace (B : Cups D) (t : E) (hP : IsUnit P) :
    (Frame.ofContraction (replace T hP)).matrix B t =
    Pᴴ * (Frame.ofContraction T).matrix B t * P := by
  let F := Frame.ofContraction T
  let G := Frame.ofContraction (replace T hP)
  have hA : G.A B = Pᴴ * F.A B := by
    apply Matrix.ext
    intro j i
    change B.P (F.Y i) (G.X j) = _
    rw [replace_X, map_sum, Matrix.mul_apply]
    simp only [F, Frame.A, Matrix.of_apply, Matrix.conjTranspose_apply, B.pR]
  have hQ : G.Q B = F.Q B * P := by
    apply Matrix.ext
    intro j i
    change B.Q.flip (F.Y j) (G.X i) = _
    rw [replace_X, map_sum, Matrix.mul_apply]
    simp only [F, Frame.Q, Matrix.of_apply, AddMonoidHom.flip_apply, B.qL, mul_comm]
  change G.matrix B t = Pᴴ * F.matrix B t * P
  rw [Frame.matrix, hA, hQ, Frame.matrix, Pairing.projection, Pairing.projection,
    Matrix.conjTranspose_mul, ← mul_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, mul_assoc]

/-- An arbitrary socle-valued target can be compared with a matrix in
another basis, without assuming anything about that matrix's order. -/
theorem socle {M H : Matrix ι ι E} (hI : I ^ n = ⊥) (hs : ∀ r ∈ I, star r ∈ I)
    (hp : P.map (Ideal.Quotient.mk I) = 1) (eq : Pᴴ * M * P = H)
    (ann : ∀ r ∈ I, ∀ i j, r * H i j = 0) : M = H := by
  have hz : (P - 1).map (Ideal.Quotient.mk I) = 0 := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), hp, sub_self]
  have h := Normalize.zero_mod_iff.mp hz
  have left : Pᴴ * H = H := by
    suffices (P - 1)ᴴ * H = 0 by
      rwa [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, one_mul, sub_eq_zero] at this
    apply Matrix.ext
    intro i j
    exact Finset.sum_eq_zero fun l _ => ann _ (hs _ (h l i)) l j
  have right : H * P = H := by
    suffices H * (P - 1) = 0 by rwa [mul_sub, mul_one, sub_eq_zero] at this
    apply Matrix.ext
    intro i j
    exact Finset.sum_eq_zero fun l _ => by rw [mul_comm, ann _ (h l j)]
  have hu := Normalize.unit_of_one_mod hI hp
  have hu' : IsUnit Pᴴ := by
    have hh : (Pᴴ - 1).map (Ideal.Quotient.mk I) = 0 := by
      rw [← Matrix.conjTranspose_one (n := ι) (α := E), ← Matrix.conjTranspose_sub]
      exact Normalize.zero_mod_iff.mpr fun i j => hs _ (h j i)
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)] at hh
    exact Normalize.unit_of_one_mod hI (sub_eq_zero.mp hh)
  exact hu'.mul_left_cancel (hu.mul_right_cancel (eq.trans (by rw [left, right])))


section Coefficients
open DualNumber TrivSqZeroExt Frobenius Boundary OldPrimes EquationSix

variable {R : Type*} [CommRing R] [StarRing R]
  [Module R[ε] C₀] [Module R[ε] C₁] [Module R[ε] C₂] [Module R[ε] C₃]
  {d : C₀ →ₗ[R[ε]] C₁} {δ : C₁ →ₗ[R[ε]] C₂} {g : C₂ →ₗ[R[ε]] C₃}
  {M : Matrix ι ι R[ε]} (L : Contraction d δ g (action M))

omit [StarRing R] in
/-- The homotopy of the contraction supplies the stronger comparison
of representatives in the newly selected basis. -/
theorem same {a : ι → C₁} (hP : IsUnit (coords L a))
    (ha : ∀ i, Comparison.Closed δ (a i)) (i : ι) :
    Same d ((Frame.ofContraction (replace L hP)).X i) (a i) := by
  obtain ⟨z,hz⟩ := ha i
  refine ⟨L.s₁ (a i), L.s₂ z, ?_⟩
  have hx : (Frame.ofContraction (replace L hP)).X i = L.i₁ (L.p₁ (a i)) := by
    change L.i₁ (coords L a *ᵥ Pi.single i 1) = L.i₁ (L.p₁ (a i))
    rw [Matrix.mulVec_single_one]
    rfl
  rw [hx, ← map_smul, ← hz]
  exact (LinearMap.congr_fun L.homotopy₁ (a i)).symm


variable {W Γ S U : Type*} [AddCommGroup W] [Module R W] [Group Γ]
  {f : Translation.Form R W}
  {A : Sites Γ S} {c : Cochain f Γ ι} {dir : Direction Γ R}
  {B : Cups δ} {tr : A.Top R →ₗ[R] R}
  [DecidableEq S] [Fintype S] {old : Finset S} {k : Rˣ}
  (K : Kummer A c.χ old) (J : Realization A c dir B tr U) (p : ι → U) (u : S → ι → W)
  {m : Ideal R[ε]} [m.IsMaximal] [StarRing (R[ε] ⧸ m)]

/-- For a general target one obtains a congruence by a matrix reducing to
the identity. For a target killed by the maximal ideal one gets equality
in the original bases. -/
theorem prescribe {t : R[ε]} (ht : t + t = 1)
    (hI : m ^ n = ⊥) (starMap : ∀ s, Ideal.Quotient.mk m (star s) = star (Ideal.Quotient.mk m s))
    (minimal : M.map (Ideal.Quotient.mk m) = 0)
    (residual : ResidualCup m g B)
    (bd : ∀ y, g y = 0 → ∀ z, B.P y (d z) ∈ m)
    (rad : ∀ y, g y = 0 →
      (∀ x, δ x ∈ m • (⊤ : Submodule R[ε] C₂) → B.P y x ∈ m) →
      ∃ z, y - δ z ∈ m • (⊤ : Submodule R[ε] C₂))
    (hc : J.Cycles p (OldPrimes.extend A c u))
    (ha : Aligned L m (J.lift p (OldPrimes.extend A c u)))
    (ho : OldData A old c u)
    (marks : ∀ v, v = A.q₀ ∨ v = A.q₁ → c.Silent (A.σ v) ∧ K.unramified c v)
    (test : ∀ v, v ∈ old ∨ v = A.q₀ ∨ v = A.q₁ → A.generatorTest c dir tr k v)
    (fixed : ∀ v, v ∉ old → v ≠ A.q₀ → v ≠ A.q₁ → ∀ l, dir.ψ (A.loc v l) = 0)
    (kills : ∀ z, tr (A.compact c.χ z) = 0) (real : star (k : R) = k) :

    let F := Frame.ofContraction L
    let b := K.prepare c u (show t.fst + t.fst = 1 from congrArg fst ht)
    let H := Pairing.deform 0 ((k : R) • (b.value (A.σ A.q₁) - b.value (A.σ A.q₀))ᵀ)
    let V := coords L (J.lift p (OldPrimes.extend A c u))
    Normalize.Normalized m t (F.A B) (F.Q B) M
      (Pairing.projection t (F.A B) (F.Q B)) (F.matrix B t) ∧
    V.map (Ideal.Quotient.mk m) = 1 ∧ IsUnit V ∧ Vᴴ * F.matrix B t * V = H ∧
      ((∀ r ∈ m, ∀ i j, r * H i j = 0) → F.matrix B t = H) := by
  have hv := coords_id L ha
  have hu := Normalize.unit_of_one_mod hI hv
  have eq := J.equation_six p u (replace L hu) K ht hc
    (same L hu (fun i => ⟨_, J.lift_d p _ hc i⟩)) ho marks test fixed kills real
  rw [matrix_replace] at eq
  have hs (r : R[ε]) (h : r ∈ m) : star r ∈ m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, starMap, Ideal.Quotient.eq_zero_iff_mem.mpr h, star_zero]
  exact ⟨Frame.normalized_of_nondegenerate L residual starMap ht hI minimal bd rad,
    hv, hu, eq, socle hI hs hv eq⟩

end Coefficients
end Selmer.Transport

#print axioms Selmer.Transport.matrix_replace
#print axioms Selmer.Transport.socle
#print axioms Selmer.Transport.same
#print axioms Selmer.Transport.prescribe

