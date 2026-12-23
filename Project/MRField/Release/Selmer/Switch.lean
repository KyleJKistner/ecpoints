import MRField.Release.Selmer.Presentation
import MRField.Release.Selmer.Inflation
import MRField.Release.Selmer.Transport

/-!
# A single switch on the original presentation

This statement uses only the residual agreement of the chosen lifts.
It combines the chain contraction, cochain calculation, scalar inflation
and old-place normalization. The remaining reciprocity tests are on two
scalar generators at the new marks. Constructing the arithmetic inputs
and obtaining a prime with the required Frobenius are outside this lemma.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Switch
open Matrix Comparison Transport Reduction DualNumber TrivSqZeroExt
open Frobenius Boundary OldPrimes EquationSix Inflation
open scoped Selmer.Pairing

variable {R ι P C₀ C₁ C₂ : Type*} [CommRing R] [StarRing R] [Fintype ι] [DecidableEq ι]
  [AddCommGroup P] [Module R[ε] P] [AddCommGroup C₀] [Module R[ε] C₀]
  [AddCommGroup C₁] [Module R[ε] C₁] [AddCommGroup C₂] [Module R[ε] C₂]
  {C : ℕ → Type*} [∀ j, AddCommGroup (C j)] [∀ j, Module R[ε] (C j)]
  {d₀ : C₀ →ₗ[R[ε]] C₁} {D : C₁ →ₗ[R[ε]] C₂} {d₂ : C₂ →ₗ[R[ε]] C 0}
  {d : ∀ j, C j →ₗ[R[ε]] C (j+1)} {ι₃ : P →ₗ[R[ε]] C 0}
  {M : Matrix ι ι R[ε]} {T : Tail.Model d₀ D d₂ d ι₃ (action M)}
  {m : Ideal R[ε]} {n : ℕ} {t : R[ε]} {B : Cups D} {h : (ι → R[ε]) →ₗ[R[ε]] C₁}

theorem aligned (model : Presentation.IsPresentation m t h B T) {a : ι → C₁}
    (basis : ∀ i, ∃ v, a i - (h (Pi.single i 1) + d₀ v) ∈ m • (⊤ : Submodule R[ε] C₁)) :
    Aligned T.low m a := by
  intro i
  obtain ⟨v,hv⟩ := basis i
  refine ⟨v, ?_⟩
  have e := Submodule.add_mem _ hv (model.lifts (Pi.single i 1))
  convert e using 1
  abel

variable {G₂ G₃ G₄ U₁ U₂ A₁ A₂ L₃ : Type*}
  [AddCommGroup G₂] [Module R G₂] [AddCommGroup G₃] [Module R G₃]
  [AddCommGroup G₄] [Module R G₄] [AddCommGroup U₁] [Module R U₁]
  [AddCommGroup U₂] [Module R U₂] [AddCommGroup A₁] [Module R A₁]
  [AddCommGroup A₂] [Module R A₂] [AddCommGroup L₃] [Module R L₃]
  {Q : Trace.Scalar R G₂ G₃ G₄ U₁ U₂ A₁ A₂ L₃}
  {inv : LinearMap.ker Q.dL →ₗ[R] R} {τ : G₃ × U₂ × Q.ActiveQuot →ₗ[R] R}
  {W Γ S U : Type*} [AddCommGroup W] [Module R W] [Group Γ]
  {f : Translation.Form R W} {A : Sites Γ S} {c : Cochain f Γ ι} {dir : Direction Γ R}
  [DecidableEq S] [Fintype S] {old : Finset S} {k : Rˣ}
  (I : Maps A c.χ Q) (K : Kummer A c.χ old)
  (J : Realization A c dir B (I.tr τ) U) (p : ι → U) (u : S → ι → W)


/-- A.6 and equation (6), in the bases fixed before the new coefficients
were computed. The new matrix is obtained up to congruence in general and
exactly on the socle, where the induction in (5) takes place. -/
theorem one_switch (model : Presentation.IsPresentation m t h B T)
    (ht : t + t = 1) (hI : m ^ n = ⊥) (hs : ∀ r ∈ m, star r ∈ m)
    (hc : J.Cycles p (OldPrimes.extend A c u))
    (basis : ∀ i, ∃ v, J.lift p (OldPrimes.extend A c u) i - (h (Pi.single i 1) + d₀ v)
      ∈ m • (⊤ : Submodule R[ε] C₁))
    (ho : OldData A old c u)
    (marks : ∀ v, v = A.q₀ ∨ v = A.q₁ → c.Silent (A.σ v) ∧ K.unramified c v)
    (gens : ∀ v : old, Nonempty (Generator A R v))
    (unram : ∀ v : old, ∀ g ∈ A.inertia v, dir.ψ (A.loc v g) = 0)
    (fixed : ∀ v, v ∉ old → v ≠ A.q₀ → v ≠ A.q₁ → ∀ l, dir.ψ (A.loc v l) = 0)
    (trace : Q.IsTrace inv τ) (recip : I.Reciprocity inv dir k) (real : star (k : R) = k) :
    let b := K.prepare c u (show t.fst + t.fst = 1 from congrArg fst ht)
    let H := (k : R) • (b.value (A.σ A.q₁) - b.value (A.σ A.q₀))ᵀ
    let V := coords T.low (J.lift p (OldPrimes.extend A c u))
    V.map (Ideal.Quotient.mk m) = 1 ∧ IsUnit V ∧ Vᴴ * M * V = Pairing.deform 0 H ∧
      ((∀ r ∈ m, ∀ i j, r.fst * H i j = 0) → M = Pairing.deform 0 H) := by
  have hv := coords_id T.low (aligned model basis)
  have hu := Normalize.unit_of_one_mod hI hv
  have half : t.fst + t.fst = 1 := congrArg fst ht
  have test := I.tests K half trace ho marks gens unram recip
  have he := J.equation_six p u (Transport.replace T.low hu) K ht hc
    (Transport.same T.low hu (fun i => ⟨_, J.lift_d p _ hc i⟩)) ho marks test fixed (I.kills trace) real
  rw [matrix_replace, Frame.matrix, model.dual.1, one_mul] at he
  refine ⟨hv, hu, he, fun ann => socle hI hs hv he ?_⟩
  intro r hr i j
  apply TrivSqZeroExt.ext
  · simp
  · simpa only [DualNumber.snd_mul, Pairing.deform_fst, Pairing.deform_snd,
      Matrix.zero_apply, mul_zero, add_zero, snd_zero] using ann r hr i j

end Selmer.Switch

#print axioms Selmer.Switch.aligned
#print axioms Selmer.Switch.one_switch

