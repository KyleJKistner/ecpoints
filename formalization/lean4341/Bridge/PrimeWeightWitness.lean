import Bridge.PrimeWeightSites

/-!
# Continuous comparison with a separately supplied direction

This is the argument of Selmer.ContinuousSwitch with arithmetic
readings separated from the cyclotomic generators. The altered
finite Frobenius coordinates give precisely the same normalized
inputs to Measured.construct_of_residual.
-/

set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.Weight
open Selmer Cyclotomic KummerAction Frobenius Boundary Inflation CochainLift OldPrimes
  DualNumber TrivSqZeroExt ContinuousFibre ResidualRows ProjectiveTables Primitive
open Matrix Reduction ResidualSplitting Selmer.ActionSwitch Filter
open scoped Selmer.Pairing

variable {k F R Γ Λ S W V ι : Type*} [Field k] [Field F] [Group Γ] [Group Λ]
  [CommRing R] [StarRing R] [Algebra k R] [AddCommGroup W] [Module R W]
  {f : Translation.Form R W} {c : Cochain f Γ ι} {D : Roots k F}
  {L : Γ →* (F →+* F)} {A : Sites Γ S} {H : Sites Λ S}
  {old : Finset S} [DecidableEq S] [Fintype S] {N : Λ → Filter Λ} {O : ∀ v, H.D v → Filter (H.D v)}
  [FiniteDimensional k R]
  {s : Square H A}
  {T : ScalarRealization.Data H ((D.χ L).comp s.π) N O}
  {dir : Direction Γ R} {E : Diagram H ((Jet.L c dir).comp s.π) N O}
  {u : S → ι → W}

structure Witness (s : Square H A) (T : ScalarRealization.Data H ((D.χ L).comp s.π) N O)
    (E : Diagram H ((Jet.L c dir).comp s.π) N O) (old : Finset S) (u : S → ι → W) where
  K : Kummer A c.χ old
  cyclo : c.χ = D.cyclo L (algebraMap k R)
  real : ∀ g, star (dir.ψ g) = dir.ψ g
  gl : LC₁ N s.π
  ll : ∀ v, LC₁ (O v) (s.r v)
  pos : E.AtFixed (s := s) u old
  ho : OldData A old c u
  gen : ∀ v, v = A.q₀ ∨ v = A.q₁ →
    ∀ g, ∃ (n : ℕ) (a : A.D v), a ∈ A.inertia v ∧ g = A.fr v ^ n * a
  marks : ∀ v, v = A.q₀ ∨ v = A.q₁ → c.Silent (A.σ v) ∧ K.unramified c v
  gens : ∀ v : old, Nonempty (Generator A R v)
  unram : ∀ v : old, ∀ g ∈ A.inertia v, dir.ψ (A.loc v g) = 0
  fixed : ∀ v, v ∉ old → v ≠ A.q₀ → v ≠ A.q₁ → ∀ g, dir.ψ (A.loc v g) = 0
  readings : ∀ {r : R}, r + r = 1 →
    (∀ z : LocalOne A R, s.reduced (T.dual R) (0, localD A c.χ z) = 0) →
    ∀ v, v = A.q₀ ∨ v = A.q₁ → ∃ Y : Generator A R v,
      s.reduced (T.dual R) (0,Y.supported (A.atLocal dir v) c.χ) = A.weight 1 v
  good : ∀ v, (E.pos v).Good (Jet.form f) (((Jet.chi c).comp s.π).comp (H.loc v))
  terms : ∀ v, (E.pos v).Terms

namespace Witness
variable (J : Witness s T E old u)

include J in
theorem contains : Selmer.Arithmetic.Contains (c := c) (X := E.X) (Y := E.Y) s u :=
  E.contains u J.K J.gen J.gl J.ll J.ho J.marks J.pos

abbrev cont := E.admissible _ _ J.good

abbrev data := Selmer.Arithmetic.fibre s J.real E.stable J.cont
  (Cyclotomic.Pair.descends c J.cyclo s T)

variable [Fintype ι] [DecidableEq ι]
abbrev columns := E.lift u J.contains

def result {t : R[ε]} (ht : t+t=1) : Matrix ι ι R :=
  let b := J.K.prepare c u (show t.fst+t.fst=1 from congrArg fst ht)
  (b.value (A.σ A.q₁) - b.value (A.σ A.q₀))ᵀ

variable [Finite R] [Module.Free R W] [Module.Finite R W]
  (U : ContinuousTail.Extension E)
  [∀ v, Module.Free R[ε] (U.U v)] [∀ v, Module.Finite R[ε] (U.U v)]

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
    (radical : ∀ z : E.Y, Subcomplex.upper H ((Jet.L c dir).comp s.π) z.val = 0 →
      (∀ x : E.X, E.differential₁ x ∈ m • (⊤ : Submodule R[ε] E.Y) →
        T.dual R (RawFibre.left H (Jet.form f) ((Jet.L c dir).comp s.π) z.val x.val) ∈ m) →
      ∃ x, z - E.differential₁ x ∈ m • (⊤ : Submodule R[ε] E.Y)) :
    Identified m t E.differential₀ E.differential₁ U.g U.d J.columns
      J.data.cups (J.result ht) := by
  let := JetRing.finite R
  let := JetRing.finite_dim k R
  let := jet_free R W
  let := jet_finite R W
  let := E.projective_X k J.terms
  let := E.projective_Y k J.terms
  let : ∀ i, Module.Projective R[ε] (U.C i) := U.projective k
  have kill := Cyclotomic.Pair.descends c J.cyclo s T
  have normal := Selmer.Arithmetic.normal s J.real E.stable J.cont kill J.gl J.ll
  have readings₀ := J.readings (show t.fst+t.fst=1 from congrArg fst ht) normal.loc
  let : Finite (R[ε] ⧸ m) := Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := m))
  have rank := rank_of_card one card
  obtain ⟨M,Q,model,hv,unit,eq,literal⟩ := Measured.construct_of_residual
    (C := U.C) (g := U.g) (d := U.d) (h := J.columns)
    J.K s J.real E.stable E.low J.cont kill u U.criterion ht nil fix U.z₃ U.zz h₀ one
    rank he hh radical J.contains (E.reprs u J.contains) J.gl J.ll J.ho J.marks J.gens
    J.unram J.fixed readings₀
  refine ⟨M,Q,model,hv,unit,eq,fun ann => ⟨literal ann,fun M' path => ?_⟩⟩
  have hs (r : R[ε]) (hr : r ∈ m) : star r ∈ m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, fix, Ideal.Quotient.eq_zero_iff_mem.mpr hr]
  exact Transfer.specialize nil hs hv eq ann path

end Witness
end ECPoints.Global.Prime.Excision.Weight
#print axioms ECPoints.Global.Prime.Excision.Weight.Witness.identify
