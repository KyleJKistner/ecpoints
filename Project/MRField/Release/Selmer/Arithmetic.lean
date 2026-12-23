import MRField.Release.Selmer.Identification
import MRField.Release.Selmer.Subcomplex
import MRField.Release.Selmer.Auxiliary

/-!
# From submodules of cochains to the marked difference

The comparison uses the actual three low differentials. No paired matrix,
skew projection, reciprocity scalar, cochain evaluation map or additive
lifting map is supplied to the theorem.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Selmer.Arithmetic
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


abbrev fibre : s.Fibre c dir (Subcomplex.restrict H ((Jet.L c dir).comp s.π) X Y stable) :=
  Subcomplex.data H ((Jet.L c dir).comp s.π) X Y stable (Jet.form f) ((Jet.chi c).comp s.π) tr
    (fun g => Jet.sim c dir real (s.π g)) (cont.compact kill) (cont.iso kill)

variable (u : S → ι → W)

def Contains : Prop :=
  (∀ (x : Γ → W) i h, s.rawOne (R := R) x (Square.pos c A (OldPrimes.extend A c u) i) h ∈ X) ∧
  (∀ z, s.rawTwo (R := R) z ∈ Y)

omit [Fintype ι] [DecidableEq ι] [Fintype S] in
theorem membership (ok : Contains (c := c) (X := X) (Y := Y) s u) :
    Square.Admissible (fibre s real stable cont kill) (OldPrimes.extend A c u) :=
  ⟨fun x i h => ⟨⟨_,ok.1 x i h⟩,rfl⟩,fun z => ⟨⟨_,ok.2 z⟩,rfl⟩⟩

omit [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] in
theorem normal (gl : LC₁ N s.π) (ll : ∀ v, LC₁ (O v) (s.r v)) :
    Identification.Normal s (fibre s real stable cont kill) := by
  refine ⟨?_⟩
  intro a b
  apply kill
  · intro g l
    exact ⟨_,gl g,_,gl l,fun i hi j hj => by dsimp only; rw [hi,hj]⟩
  · intro v g
    exact (ll v g).mono fun l e => by dsimp only; rw [e]


variable {g : Y →ₗ[R[ε]] C 0} {h : (ι → R[ε]) →ₗ[R[ε]] X}
  {k : (ι → R[ε]) →ₗ[R[ε]] Y} {j : U →ₗ[R[ε]] X} {v : P →ₗ[R[ε]] Y}
  (X₀ : Residue.Data A c.χ A.q₀) (X₁ : Residue.Data A c.χ A.q₁)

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
    (he : Tail.ExactMod (P := Y) m g (d 0)) (hh : ∀ i, Tail.ExactMod m (d i) (d (i+1)))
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
    (coprime : X₀.q.Coprime X₁.q)
    (aux : Auxiliary.Traces X₀.mark X₁.mark dir (s.reduced tr) X₀.p) :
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
  have eq := identify K s (fibre s real stable cont kill) u J X₀ X₁ model ht hI hs
    (fun i => ⟨0, by rw [e, map_zero, add_zero, sub_self]; exact Submodule.zero_mem _⟩)
    ho marks gens unram fixed (normal s real stable cont kill gl ll) coprime aux
  simp only [e] at eq
  exact ⟨M,T,model,eq⟩

end Selmer.Arithmetic

#print axioms Selmer.Arithmetic.normal
#print axioms Selmer.Arithmetic.construct
