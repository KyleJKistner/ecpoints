import MRField.Release.Selmer.CochainLift
import MRField.Release.Selmer.Residue
import MRField.Release.Selmer.Switch
import MRField.Release.Selmer.BarSymmetry
import MRField.Release.Selmer.Auxiliary

/-!
# Computing the paired matrix on a square-zero specialization
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Identification
open Matrix Comparison Transport Reduction DualNumber TrivSqZeroExt
open Frobenius Boundary OldPrimes EquationSix Inflation CochainLift
open scoped Selmer.Pairing

variable {R ι P C₀ C₁ C₂ : Type*} [CommRing R] [StarRing R] [Fintype ι] [DecidableEq ι]
  [AddCommGroup P] [Module R[ε] P] [AddCommGroup C₀] [Module R[ε] C₀]
  [AddCommGroup C₁] [Module R[ε] C₁] [AddCommGroup C₂] [Module R[ε] C₂]
  {C : ℕ → Type*} [∀ j, AddCommGroup (C j)] [∀ j, Module R[ε] (C j)]
  {d₀ : C₀ →ₗ[R[ε]] C₁} {D : C₁ →ₗ[R[ε]] C₂} {d₂ : C₂ →ₗ[R[ε]] C 0}
  {d : ∀ j, C j →ₗ[R[ε]] C (j+1)} {ι₃ : P →ₗ[R[ε]] C 0}
  {M : Matrix ι ι R[ε]} {T : Tail.Model d₀ D d₂ d ι₃ (action M)}
  {m : Ideal R[ε]} {n : ℕ} {t : R[ε]} {B : Cups D} {h : (ι → R[ε]) →ₗ[R[ε]] C₁}
  {W Γ S U : Type*} [AddCommGroup W] [Module R W] [Group Γ]
  {f : Translation.Form R W} {A : Sites Γ S} {c : Cochain f Γ ι} {dir : Direction Γ R}
  [DecidableEq S] [Fintype S] {old : Finset S} {k : Rˣ}
  (K : Kummer A c.χ old)

  {Λ : Type*} [Group Λ] {H : Sites Λ S} (s : Square H A) (F : s.Fibre c dir D)

/-- Only pullbacks of the finite tables are involved. No condition is placed on
the trace of a discontinuous boundary. -/
structure Normal
    (s : Square H A) (F : s.Fibre c dir D) : Prop where
  kill : ∀ (a : Γ → Γ → R) (b : LocalOne A R),
    F.tr (RawFibre.cob H ((Jet.chi c).comp s.π)
      (fun g h => inl (a (s.π g) (s.π h))) (fun v g => inl (b v (s.r v g)))) = 0

namespace Normal
variable {s F} (N : Normal s F)
include N

omit [Fintype ι] [DecidableEq ι] [DecidableEq S] [Fintype S] in
theorem boundary (a : Γ → Γ → R) (b : LocalOne A R) :
    s.reduced F.tr (Boundary.d₂ c.χ a, A.restrict₂ a - localD A c.χ b) = 0 := by
  have e :
      s.top (Boundary.d₂ c.χ a, A.restrict₂ a - localD A c.χ b) =
      RawFibre.cob H ((Jet.chi c).comp s.π)
      (fun g h => inl (a (s.π g) (s.π h))) (fun v g => inl (b v (s.r v g))) := by
    apply Prod.ext
    · funext g h l
      apply TrivSqZeroExt.ext <;> simp [Square.top, RawFibre.cob, Bar.s2, Boundary.d₂,
        DualNumber.snd_mul]
    · funext v g h
      apply TrivSqZeroExt.ext <;> simp [Square.top, RawFibre.cob, Sites.restrict₂,
        localD, Inflation.d₁, Bar.s1, s.loc, DualNumber.snd_mul]
  change (F.tr _).fst = _
  rw [e, N.kill]
  rfl

omit [Fintype ι] [DecidableEq ι] [DecidableEq S] [Fintype S] in
theorem global (a : Γ → Γ → R) :
    s.reduced F.tr (A.compact c.χ a) = 0 := by
  have e : localD A c.χ 0 = 0 := by funext v g h; simp [localD, Inflation.d₁]
  simpa only [e, sub_zero] using! N.boundary a 0

omit [Fintype ι] [DecidableEq ι] [DecidableEq S] [Fintype S] in
theorem loc (z : LocalOne A R) : s.reduced F.tr (0, localD A c.χ z) = 0 := by
  have h₁ : Boundary.d₂ c.χ 0 = 0 := by funext g h i; simp [Boundary.d₂]
  have h₂ : A.restrict₂ (0 : Γ → Γ → R) = 0 := rfl
  have h := N.boundary 0 z
  rw [h₁, h₂, zero_sub, show ((0, -localD A c.χ z) : A.Top R) = -(0,localD A c.χ z)
    from Prod.ext (neg_zero.symm) rfl, map_neg, neg_eq_zero] at h
  exact h

include K in
omit [Fintype S] [Fintype ι] [DecidableEq ι] in
theorem tests {u : S → ι → W} {b : R} (half : b + b = 1) (ho : OldData A old c u)
    (gens : ∀ v : old, Nonempty (Generator A R v))
    (unram : ∀ v : old, ∀ g ∈ A.inertia v, dir.ψ (A.loc v g) = 0)
    (rec : ∀ v, v = A.q₀ ∨ v = A.q₁ → ∃ Y : Generator A R v,
      s.reduced F.tr (0,Y.supported (A.atLocal dir v) c.χ) = A.weight 1 v)
    (v : S) (hv : v ∈ old ∨ v = A.q₀ ∨ v = A.q₁) :
    A.generatorTest c dir (s.reduced F.tr) 1 v := by
  rcases hv with hv | hv
  · obtain ⟨Y⟩ := gens ⟨v,hv⟩
    refine ⟨Y.generate, Y.y, Y.add, Y.inert, Y.fr, ?_⟩
    change s.reduced F.tr (0, Y.supported (A.atLocal dir v) c.χ) = A.weight 1 v
    obtain ⟨z,hz⟩ := Y.supported_boundary (A.atLocal dir v) (ho ⟨v,hv⟩).2 half (unram ⟨v,hv⟩)
    rw [← hz, N.loc, Sites.weight, if_neg (K.apart ⟨v,hv⟩).1, if_neg (K.apart ⟨v,hv⟩).2]
  · obtain ⟨Y,hY⟩ := rec v hv
    exact ⟨Y.generate, Y.y, Y.add, Y.inert, Y.fr, hY⟩
end Normal


variable (u : S → ι → W) (J : Square.Admissible F (OldPrimes.extend A c u))
  (X : Residue.Data A c.χ A.q₀) (Y : Residue.Data A c.χ A.q₁)

abbrev representatives (i : ι) : C₁ :=
  J.first (fun g => c.x g i) i (fun v => OldPrimes.extend A c u v i)

/-- Equation (6) on the deformed complex. No cochain Realization,
test value, common unit or equality of old cohomology classes is a premise. -/
theorem identify (model : Presentation.IsPresentation m t h F.cups T)
    (ht : t + t = 1) (hI : m ^ n = ⊥) (hs : ∀ r ∈ m, star r ∈ m)
    (basis : ∀ i, ∃ v, representatives s F u J i - (h (Pi.single i 1) + d₀ v)
      ∈ m • (⊤ : Submodule R[ε] C₁))
    (ho : OldData A old c u)
    (marks : ∀ v, v = A.q₀ ∨ v = A.q₁ → c.Silent (A.σ v) ∧ K.unramified c v)
    (gens : ∀ v : old, Nonempty (Generator A R v))
    (unram : ∀ v : old, ∀ g ∈ A.inertia v, dir.ψ (A.loc v g) = 0)
    (fixed : ∀ v, v ∉ old → v ≠ A.q₀ → v ≠ A.q₁ → ∀ l, dir.ψ (A.loc v l) = 0)
    (trace : Normal s F)
    (coprime : X.q.Coprime Y.q)
    (data : Auxiliary.Traces X.mark Y.mark dir (s.reduced F.tr) X.p) :
    let b := K.prepare c u (show t.fst + t.fst = 1 from congrArg fst ht)
    let Z := (b.value (A.σ A.q₁) - b.value (A.σ A.q₀))ᵀ
    let V := coords T.low (representatives s F u J)
    V.map (Ideal.Quotient.mk m) = 1 ∧ IsUnit V ∧ Vᴴ * M * V = Pairing.deform 0 Z ∧
      ((∀ r ∈ m, ∀ i j, r.fst * Z i j = 0) → M = Pairing.deform 0 Z) := by
  have half : t.fst + t.fst = 1 := congrArg fst ht
  have recorded := Auxiliary.marks (X₀ := X.mark) (X₁ := Y.mark) coprime data
  have test := trace.tests K half ho gens unram recorded
  have change : ∀ i, Square.Unchanged A dir (Square.pos c A (OldPrimes.extend A c u) i) :=
    by
      have ch := Square.unchanged (K.conditions c u half ho marks test fixed)
      exact ch
  let L := J.realize change
  have hc : L.Cycles id (OldPrimes.extend A c u) := J.cycles change
  have hv := coords_id T.low (Switch.aligned model basis)
  have hu := Normalize.unit_of_one_mod hI hv
  have he := L.equation_six id u (Transport.replace T.low hu) K ht hc
    (Transport.same T.low hu (fun i => ⟨_, L.lift_d id _ hc i⟩))
    ho marks test fixed trace.global (star_one R)
  rw [matrix_replace, Frame.matrix, model.dual.1, one_mul] at he
  simp only [one_smul] at he
  refine ⟨hv, hu, he, fun ann => socle hI hs hv he ?_⟩
  intro r hr i j
  apply TrivSqZeroExt.ext
  · simp
  · simpa only [DualNumber.snd_mul, Pairing.deform_fst, Pairing.deform_snd,
      Matrix.zero_apply, mul_zero, add_zero, snd_zero] using ann r hr i j


end Selmer.Identification

#print axioms Selmer.Identification.Normal.tests
#print axioms Selmer.Identification.identify
