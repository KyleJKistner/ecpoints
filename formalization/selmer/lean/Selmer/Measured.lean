import Selmer.Arithmetic
import Selmer.ResidualSplitting

/-!
# Identification from measured local invariant values

The local input consists of two normalized scalar evaluations on
unramified classes. The old-prime evaluations still follow by descent.
We also give a version using only cohomology of the residue complex
to choose complements and degree-two representatives.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Measured
open Identification

section Identification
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

variable (u : S → ι → W) (J : Square.Admissible F (OldPrimes.extend A c u))

/-- A presentation with the specified normalized trace readings has the
claimed marked Frobenius difference after transport of its basis. -/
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
    (rec : ∀ v, v = A.q₀ ∨ v = A.q₁ → ∃ Y : Generator A R v,
      s.reduced F.tr (0,Y.supported (A.atLocal dir v) c.χ) = A.weight 1 v) :
    let b := K.prepare c u (show t.fst + t.fst = 1 from congrArg fst ht)
    let Z := (b.value (A.σ A.q₁) - b.value (A.σ A.q₀))ᵀ
    let V := coords T.low (representatives s F u J)
    V.map (Ideal.Quotient.mk m) = 1 ∧ IsUnit V ∧ Vᴴ * M * V = Pairing.deform 0 Z ∧
      ((∀ r ∈ m, ∀ i j, r.fst * Z i j = 0) → M = Pairing.deform 0 Z) := by
  have half : t.fst + t.fst = 1 := congrArg fst ht
  have test := trace.tests K half ho gens unram rec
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



end Identification

section Construction
open Arithmetic ResidualSplitting
open Matrix Reduction DualNumber TrivSqZeroExt
open Frobenius Boundary OldPrimes Inflation CochainLift
open Identification Subcomplex Primitive
open scoped Selmer.Pairing

variable {R ι P U : Type*} [CommRing R] [StarRing R] [Fintype ι] [DecidableEq ι]
  [AddCommGroup P] [Module R[ε] P] [AddCommGroup U] [Module R[ε] U]
  {C : ℕ → Type*} [∀ j, AddCommGroup (C j)] [∀ j, Module R[ε] (C j)]
  {d : ∀ j, C j →ₗ[R[ε]] C (j+1)}
  {m : Ideal R[ε]} {n : ℕ} {t : R[ε]}
  {W Γ S : Type*} [AddCommGroup W] [Module R W] [Group Γ]
  {f : Translation.Form R W} {A : Sites Γ S} {c : Cochain f Γ ι} {dir : Direction Γ R}
  [DecidableEq S] [Fintype S] {old : Finset S}
  (K : Kummer A c.χ old)
  {Λ : Type*} [Group Λ] {H : Sites Λ S} (s : Square H A)
  {N : Λ → Filter Λ} {O : ∀ v, H.D v → Filter (H.D v)}
  {X : Submodule R[ε] (RawFibre.One H (Jet.V R W))}
  {Y : Submodule R[ε] (RawFibre.Two H (Jet.V R W))}
  {B : Submodule R[ε] (Jet.V R W × (S → Jet.V R W))}
  {tr : H.Top R[ε] →ₗ[R[ε]] R[ε]}


variable (real : ∀ g, star (dir.ψ g) = dir.ψ g)
  (stable : ∀ x : X, RawFibre.diff H ((Jet.L c dir).comp s.π) x.val ∈ Y)
  (bottom : ∀ x : B, BarSymmetry.bottom H ((Jet.L c dir).comp s.π) x.val.1 x.val.2 ∈ X)
  (cont : Subcomplex.Admissible H ((Jet.L c dir).comp s.π) X Y B (Jet.form f) ((Jet.chi c).comp s.π) N O)
  (kill : Descends H ((Jet.chi c).comp s.π) tr N O)


variable (u : S → ι → W)
variable {g : Y →ₗ[R[ε]] C 0} {h : (ι → R[ε]) →ₗ[R[ε]] X}
  {k : (ι → R[ε]) →ₗ[R[ε]] Y} {j : U →ₗ[R[ε]] X} {v : P →ₗ[R[ε]] Y}

set_option maxHeartbeats 1500000 in
/-- The cochain-level arithmetic identification. Choose h on the displayed
representatives before splitting off the contractible summands. Its residual
basis property is in decomp. The old cohomology basis is then transported
by the matrix V constructed in the conclusion. -/
theorem construct [Module.Projective R[ε] X] [Module.Projective R[ε] Y]
    [∀ i, Module.Projective R[ε] (C i)] [Finite R[ε]] [m.IsMaximal]
    (criterion : ∀ z, g z = 0 ↔ upper H ((Jet.L c dir).comp s.π) z.val = 0)
    (ht : t + t = 1) (hI : m ^ n = ⊥)
    (fix : ∀ r, Ideal.Quotient.mk m (star r) = Ideal.Quotient.mk m r)
    (z₃ : d 0 ∘ₗ g = 0) (zz : ∀ i, d (i+1) ∘ₗ d i = 0)
    (decomp : Tail.LowDegrees m (Subcomplex.restrict₀ H ((Jet.L c dir).comp s.π) X B bottom)
      (Subcomplex.restrict H ((Jet.L c dir).comp s.π) X Y stable) g h j k v)
    (he : Tail.ExactMod m g (d 0)) (hh : ∀ i, Tail.ExactMod m (d i) (d (i+1)))
    (radical : ∀ z : Y, upper H ((Jet.L c dir).comp s.π) z.val = 0 →
      (∀ x : X, (Subcomplex.restrict H ((Jet.L c dir).comp s.π) X Y stable) x ∈ m • (⊤ : Submodule R[ε] Y) →
        tr (RawFibre.left H (Jet.form f) ((Jet.L c dir).comp s.π) z.val x.val) ∈ m) →
      ∃ x, z - (Subcomplex.restrict H ((Jet.L c dir).comp s.π) X Y stable) x ∈ m • (⊤ : Submodule R[ε] Y))
    (ok : Contains (c := c) (X := X) (Y := Y) s u)
    (reprs : ∀ i, (h (Pi.single i 1)).val =
      s.rawOne (fun a => c.x a i) (Square.pos c A (OldPrimes.extend A c u) i) (fun l => (OldPrimes.extend A c u) l i))
    (gl : LC₁ N s.π) (ll : ∀ l, LC₁ (O l) (s.r l))
    (ho : OldData A old c u)
    (marks : ∀ l, l = A.q₀ ∨ l = A.q₁ → c.Silent (A.σ l) ∧ K.unramified c l)
    (gens : ∀ l : old, Nonempty (Generator A R l))
    (unram : ∀ l : old, ∀ a ∈ A.inertia l, dir.ψ (A.loc l a) = 0)
    (fixed : ∀ l, l ∉ old → l ≠ A.q₀ → l ≠ A.q₁ → ∀ a, dir.ψ (A.loc l a) = 0)
    (rec : ∀ v, v = A.q₀ ∨ v = A.q₁ → ∃ Y : Generator A R v,
      s.reduced tr (0,Y.supported (A.atLocal dir v) c.χ) = A.weight 1 v) :
    let b := K.prepare c u (show t.fst + t.fst = 1 from congrArg fst ht)
    let Z := (b.value (A.σ A.q₁) - b.value (A.σ A.q₀))ᵀ
    ∃ M : Matrix ι ι R[ε], ∃ T : Tail.Model
      (Subcomplex.restrict₀ H ((Jet.L c dir).comp s.π) X B bottom)
      (Subcomplex.restrict H ((Jet.L c dir).comp s.π) X Y stable) g d (g ∘ₗ v) (action M),
      Presentation.IsPresentation m t h (RawFibre.Data.cups (fibre s real stable cont kill)) T ∧
      let V := Transport.coords T.low (fun i => h (Pi.single i 1))
      V.map (Ideal.Quotient.mk m) = 1 ∧ IsUnit V ∧ Vᴴ * M * V = Pairing.deform 0 Z ∧
        ((∀ r ∈ m, ∀ i j, r.fst * Z i j = 0) → M = Pairing.deform 0 Z) := by
  obtain ⟨M,T,model⟩ := cont.minimal_skew kill (fun a => Jet.sim c dir real (s.π a))
    criterion hI z₃ zz decomp he hh fix ht radical
  have hs (r : R[ε]) (hr : r ∈ m) : star r ∈ m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, fix, Ideal.Quotient.eq_zero_iff_mem.mpr hr]
  let J := membership s real stable cont kill u ok
  have e : representatives s (fibre s real stable cont kill) u J = fun i => h (Pi.single i 1) := by
    funext i
    apply Subtype.ext
    exact (J.eval_first _ i _).trans (reprs i).symm
  have eq := Measured.identify K s (fibre s real stable cont kill) u J model ht hI hs
    (fun i => ⟨0, by rw [e, map_zero, add_zero, sub_self]; exact Submodule.zero_mem _⟩)
    ho marks gens unram fixed (normal s real stable cont kill gl ll) rec
  simp only [e] at eq
  exact ⟨M,T,model,eq⟩

set_option maxHeartbeats 1500000 in
/-- Given vanishing in degree zero, representatives for degree one
and equality of the two residual cohomology ranks, construct the
low-degree splitting and the measured presentation together. -/
theorem construct_of_residual [Module.Projective R[ε] X] [Module.Projective R[ε] Y]
    [∀ i, Module.Projective R[ε] (C i)] [Finite R[ε]] [m.IsMaximal]
    (criterion : ∀ z, g z = 0 ↔ upper H ((Jet.L c dir).comp s.π) z.val = 0)
    (ht : t + t = 1) (hI : m ^ n = ⊥)
    (fix : ∀ r, Ideal.Quotient.mk m (star r) = Ideal.Quotient.mk m r)
    (z₃ : d 0 ∘ₗ g = 0) (zz : ∀ i, d (i+1) ∘ₗ d i = 0)
    (h₀ : ∀ z, Subcomplex.restrict₀ H ((Jet.L c dir).comp s.π) X B bottom z ∈
      m • (⊤ : Submodule R[ε] X) → z ∈ m • (⊤ : Submodule R[ε] B))
    (one : Classes m (Subcomplex.restrict₀ H ((Jet.L c dir).comp s.π) X B bottom)
      (Subcomplex.restrict H ((Jet.L c dir).comp s.π) X Y stable) h)
    (rank : Nonempty (cohomology m
      (Subcomplex.restrict₀ H ((Jet.L c dir).comp s.π) X B bottom)
      (Subcomplex.restrict H ((Jet.L c dir).comp s.π) X Y stable) ≃ₗ[R[ε]]
      cohomology m (Subcomplex.restrict H ((Jet.L c dir).comp s.π) X Y stable) g))
    (he : Tail.ExactMod m g (d 0)) (hh : ∀ i, Tail.ExactMod m (d i) (d (i+1)))
    (radical : ∀ z : Y, upper H ((Jet.L c dir).comp s.π) z.val = 0 →
      (∀ x : X, (Subcomplex.restrict H ((Jet.L c dir).comp s.π) X Y stable) x ∈ m • (⊤ : Submodule R[ε] Y) →
        tr (RawFibre.left H (Jet.form f) ((Jet.L c dir).comp s.π) z.val x.val) ∈ m) →
      ∃ x, z - (Subcomplex.restrict H ((Jet.L c dir).comp s.π) X Y stable) x ∈ m • (⊤ : Submodule R[ε] Y))
    (ok : Contains (c := c) (X := X) (Y := Y) s u)
    (reprs : ∀ i, (h (Pi.single i 1)).val =
      s.rawOne (fun a => c.x a i) (Square.pos c A (OldPrimes.extend A c u) i) (fun l => (OldPrimes.extend A c u) l i))
    (gl : LC₁ N s.π) (ll : ∀ l, LC₁ (O l) (s.r l))
    (ho : OldData A old c u)
    (marks : ∀ l, l = A.q₀ ∨ l = A.q₁ → c.Silent (A.σ l) ∧ K.unramified c l)
    (gens : ∀ l : old, Nonempty (Generator A R l))
    (unram : ∀ l : old, ∀ a ∈ A.inertia l, dir.ψ (A.loc l a) = 0)
    (fixed : ∀ l, l ∉ old → l ≠ A.q₀ → l ≠ A.q₁ → ∀ a, dir.ψ (A.loc l a) = 0)
    (rec : ∀ v, v = A.q₀ ∨ v = A.q₁ → ∃ Y : Generator A R v,
      s.reduced tr (0,Y.supported (A.atLocal dir v) c.χ) = A.weight 1 v) :
    let b := K.prepare c u (show t.fst + t.fst = 1 from congrArg fst ht)
    let Z := (b.value (A.σ A.q₁) - b.value (A.σ A.q₀))ᵀ
    ∃ M : Matrix ι ι R[ε], ∃ T : Tail.Model
      (Subcomplex.restrict₀ H ((Jet.L c dir).comp s.π) X B bottom)
      (Subcomplex.restrict H ((Jet.L c dir).comp s.π) X Y stable) g d (g ∘ₗ sectionMap m g) (action M),
      Presentation.IsPresentation m t h (RawFibre.Data.cups (fibre s real stable cont kill)) T ∧
      let V := Transport.coords T.low (fun i => h (Pi.single i 1))
      V.map (Ideal.Quotient.mk m) = 1 ∧ IsUnit V ∧ Vᴴ * M * V = Pairing.deform 0 Z ∧
        ((∀ r ∈ m, ∀ i j, r.fst * Z i j = 0) → M = Pairing.deform 0 Z) := by
  have z₁ := Subcomplex.square₀ H ((Jet.L c dir).comp s.π) X Y stable B bottom
  have z₂ : g ∘ₗ Subcomplex.restrict H ((Jet.L c dir).comp s.π) X Y stable = 0 :=
    LinearMap.ext fun x => (criterion _).mpr (upper_diff H _ x.val)
  obtain ⟨k,decomp⟩ := exists_lowDegrees z₁ z₂ h₀ one rank
  exact Measured.construct K s real stable bottom cont kill u criterion ht hI fix z₃ zz
    decomp he hh radical ok reprs gl ll ho marks gens unram fixed rec

end Construction

end Selmer.Measured

#print axioms Selmer.Measured.identify
#print axioms Selmer.Measured.construct
#print axioms Selmer.Measured.construct_of_residual
