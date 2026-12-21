import Selmer.ActionSwitch
import Selmer.ContinuousTail

/-!
# Identification on the continuous fibre

The conclusion records both the actual paired presentation and the
coordinate matrix reducing to the identity. Literal equality along a
comparison path is restricted to a difference in the socle.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ActionSwitch
open Cyclotomic KummerAction Frobenius Boundary Inflation CochainLift OldPrimes
  DualNumber TrivSqZeroExt ContinuousFibre ResidualRows ProjectiveTables Primitive
open scoped Selmer.Pairing

variable {k F R Γ Λ S W V ι : Type*} [Field k] [Field F] [Group Γ] [Group Λ]
  [CommRing R] [StarRing R] [Algebra k R] [AddCommGroup W] [Module R W]
  {f : Translation.Form R W} {c : Cochain f Γ ι} {D : Roots k F}
  {L : Γ →* (F →+* F)} {A : Sites Γ S} {H : Sites Λ S}
  {old : Finset S} [DecidableEq S]
open Matrix Reduction ResidualSplitting

section Result
variable [Fintype ι] [DecidableEq ι]
  {B X Y : Type*}
  [AddCommGroup B] [Module R[ε] B] [AddCommGroup X] [Module R[ε] X]
  [AddCommGroup Y] [Module R[ε] Y]
  {C : ℕ → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module R[ε] (C i)]

def Identified.{a,b} (m : Ideal R[ε]) [m.IsMaximal] (t : R[ε]) (d₀ : B →ₗ[R[ε]] X) (d₁ : X →ₗ[R[ε]] Y)
    (g : Y →ₗ[R[ε]] C 0) (d : ∀ i, C i →ₗ[R[ε]] C (i+1))
    (h : (ι → R[ε]) →ₗ[R[ε]] X) (cups : Comparison.Cups d₁) (Z : Matrix ι ι R) : Prop :=
  ∃ M : Matrix ι ι R[ε],
  ∃ Q : Tail.Model d₀ d₁ g d (g ∘ₗ sectionMap m g) (action M),
    Presentation.IsPresentation.{_,_,_,_,_,_,_,a,b} m t h cups Q ∧
    let U := Transport.coords Q.low (fun i => h (Pi.single i 1))
    U.map (Ideal.Quotient.mk m) = 1 ∧ IsUnit U ∧ Uᴴ * M * U = Pairing.deform 0 Z ∧
    ((∀ r ∈ m, ∀ i j, r.fst * Z i j = 0) →
      M = Pairing.deform 0 Z ∧ ∀ M', Transfer.Joined m M M' → M' = Pairing.deform 0 Z)

end Result


variable [Fintype S] {N : Λ → Filter Λ} {O : ∀ v, H.D v → Filter (H.D v)}
  [FiniteDimensional k R]
  {P : Record D L A c old} {s : Square H A}
  {T : ScalarRealization.Data H ((D.χ L).comp s.π) N O}
  {E : Diagram H ((Jet.L c P.dir).comp s.π) N O}
  {u : S → ι → W}

structure Prepared (P : Record D L A c old) (s : Square H A)
    (T : ScalarRealization.Data H ((D.χ L).comp s.π) N O)
    (E : Diagram H ((Jet.L c P.dir).comp s.π) N O) (u : S → ι → W) where
  gl : LC₁ N s.π
  ll : ∀ v, LC₁ (O v) (s.r v)
  pos : E.AtFixed u old
  ho : OldData A old c u
  inv : P.Invariants s T
  good : ∀ v, (E.pos v).Good (Jet.form f) (((Jet.chi c).comp s.π).comp (H.loc v))
  terms : ∀ v, (E.pos v).Terms

namespace Prepared
variable (J : Prepared P s T E u)

include J in
omit [FiniteDimensional k R] in
theorem contains : Arithmetic.Contains (c := c) (X := E.X) (Y := E.Y) s u :=
  E.contains u P.K P.marks.gen J.gl J.ll J.ho P.marks_ok J.pos

abbrev cont := E.admissible _ _ J.good

abbrev data := Arithmetic.fibre s (P.marks.real R) E.stable J.cont
  (Cyclotomic.Pair.descends c P.cyclo s T)

variable [Fintype ι] [DecidableEq ι]
abbrev columns := E.lift u J.contains

def matrix (_J : Prepared P s T E u) {t : R[ε]} (ht : t+t=1) : Matrix ι ι R :=
  let b := P.K.prepare c u (show t.fst+t.fst=1 from congrArg fst ht)
  (b.value (A.σ A.q₁) - b.value (A.σ A.q₀))ᵀ


variable [Finite R] [Module.Free R W] [Module.Finite R W]
  (U : ContinuousTail.Extension E)
  [∀ v, Module.Free R[ε] (U.U v)] [∀ v, Module.Finite R[ε] (U.U v)]

set_option maxHeartbeats 2400000 in
theorem identify {m : Ideal R[ε]} [m.IsMaximal] {n : ℕ} {t : R[ε]}
    (ht : t+t=1) (nil : m^n = ⊥)
    (fix : ∀ r, Ideal.Quotient.mk m (star r) = Ideal.Quotient.mk m r)
    (h₀ : ∀ z, E.differential₀ z ∈ m • (⊤ : Submodule R[ε] E.X) →
      z ∈ m • (⊤ : Submodule R[ε] E.B))
    (one : Classes m E.differential₀ E.differential₁ J.columns)
    (card : Nat.card (cohomology m E.differential₀ E.differential₁) =
      Nat.card (cohomology m E.differential₁ U.g))
    (he : Tail.ExactMod m U.g (U.d 0))
    (hh : ∀ i, Tail.ExactMod m (U.d i) (U.d (i+1)))
    (radical : ∀ z : E.Y, Subcomplex.upper H ((Jet.L c P.dir).comp s.π) z.val = 0 →
      (∀ x : E.X, E.differential₁ x ∈ m • (⊤ : Submodule R[ε] E.Y) →
        T.dual R (RawFibre.left H (Jet.form f) ((Jet.L c P.dir).comp s.π) z.val x.val) ∈ m) →
      ∃ x, z - E.differential₁ x ∈ m • (⊤ : Submodule R[ε] E.Y)) :
    Identified m t E.differential₀ E.differential₁ U.g U.d J.columns
      J.data.cups (J.matrix ht) := by

  letI := JetRing.finite R
  letI := JetRing.finite_dim k R
  letI := jet_free R W
  letI := jet_finite R W
  letI := E.projective_X k J.terms
  letI := E.projective_Y k J.terms
  letI : ∀ i, Module.Projective R[ε] (U.C i) := U.projective k
  have kill := Cyclotomic.Pair.descends c P.cyclo s T
  have normal := Arithmetic.normal s (P.marks.real R) E.stable J.cont kill J.gl J.ll
  have rec := P.readings s T J.inv (show t.fst+t.fst=1 from congrArg fst ht) normal.loc
  letI : Finite (R[ε] ⧸ m) := Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := m))
  have rank := rank_of_card one card
  obtain ⟨M,Q,model,hv,unit,eq,literal⟩ := Measured.construct_of_residual
    (C := U.C) (g := U.g) (d := U.d) (h := J.columns)
    P.K s (P.marks.real R) E.stable E.low J.cont kill u
    U.criterion ht nil fix U.z₃ U.zz h₀ one rank he hh radical J.contains
    (E.reprs u J.contains) J.gl J.ll J.ho P.marks_ok P.gens
    (P.marks.old_unram R P.family P.apart) P.fixed_zero rec
  refine ⟨M,Q,model,hv,unit,eq,fun ann => ⟨literal ann,fun M' path => ?_⟩⟩
  have hs (r : R[ε]) (hr : r ∈ m) : star r ∈ m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, fix, Ideal.Quotient.eq_zero_iff_mem.mpr hr]
  exact Transfer.specialize nil hs hv eq ann path

end Prepared
end Selmer.ActionSwitch

#print axioms Selmer.ActionSwitch.Prepared.identify

