import Bridge.PrimeWeightDirection
import Bridge.PrimeWeightWitness

/-!
# Weighted arithmetic from a single field record

All characters, including the tests at active sites, are evaluated
with their actual amplitudes. Only the finite recording uses the
rescaled local generators. The correction is the original one.
See also Selmer.KummerActionSwitch.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000
namespace ECPoints.Global.Prime.Excision.Weight
open Selmer KummerAction Frobenius Boundary Inflation CochainLift OldPrimes
  DualNumber TrivSqZeroExt ContinuousFibre ResidualRows ProjectiveTables Primitive
open Matrix Reduction ResidualSplitting Selmer.ActionSwitch Filter LocalQuotient
open scoped Selmer.Pairing

variable {p : ℕ} [Fact p.Prime] {F R Γ Λ S W V ι : Type*} [Field F] [Group Γ] [Group Λ]
  [CommRing R] [StarRing R] [Algebra (ZMod p) R] [AddCommGroup W] [Module R W]
  {f : Translation.Form R W} {c : Cochain f Γ ι} {D : Roots (ZMod p) F}
  {L : Γ →* (F →+* F)} {A : Sites Γ S} {old : Finset S}
  {N : Λ → Filter Λ} (X : Sources (ZMod p) A N)
  {P : KummerAction.Places D L A old} (M : MarkedRoots P)
  (B : Frame (sites A X.source) p)
  (eqχ : c.χ = D.cyclo L (algebraMap (ZMod p) R))
  [AddCommGroup V] (r : Residual A old c V) [Finite W]

abbrev pair := M.pair X.source (RingHom.id (ZMod p))

abbrev dir (R : Type*) [CommRing R] [Algebra (ZMod p) R] :=
  B.direction (pair X M) R

def Fixed : Prop :=
  ∀ v, v ∉ old → v ≠ A.q₀ → v ≠ A.q₁ → ∀ g,
    (B.a A.q₁).val * (pair X M).second.η.ψ (A.loc v g) =
      (B.a A.q₀).val * (pair X M).first.η.ψ (A.loc v g)

variable [DecidableEq S]
def correct (A : Sites Γ S) (c : Cochain f Γ ι) (old : Finset S) (u : S → ι → W)
    (v : S) : ι → W :=
  if v ∈ old then c.primitive (A.σ v) else u v

variable [Fintype S] [FiniteDimensional (ZMod p) R]
  {T : ScalarRealization.Data X.full ((D.χ L).comp X.π) N X.O}
  {E : Diagram X.full ((Jet.L c (dir X M B R)).comp X.π) N X.O}
  {u : S → ι → W}
  (fixed : Fixed X M B) (pos : E.AtFixed (s := X.joint) u old)
  (h₀ : Cyclotomic.Pair.Normalized X.joint T (pair X M).first)
  (h₁ : Cyclotomic.Pair.Normalized X.joint T (pair X M).second)
  (good : ∀ v, (E.pos v).Good (Jet.form f) (((Jet.chi c).comp X.π).comp (X.full.loc v)))
  (terms : ∀ v, (E.pos v).Terms)

def witness : Witness (B.square X.joint) T E old (correct A c old u) where
  K := B.kummer ((P.family.refine X.source).kummer (algebraMap (ZMod p) R) eqχ)
  cyclo := eqχ
  real := B.real (pair X M) R
  gl := X.gl
  ll := X.ll
  pos := by
    intro v hv h₀ h₁ i
    simpa only [Square.pos,correct,ite_eq_right hv] using pos v hv h₀ h₁ i
  ho := by
    apply (old_iff X.source c _).mpr
    intro v
    simpa only [correct,ite_eq_left v.property] using P.old_data _ c eqχ r v
  gen v h := B.generate v ((pair X M).gen v h)
  marks v hv := by
    obtain ⟨hs,hi⟩ := P.marks _ c eqχ r v hv
    exact ⟨B.silent c v (by rw [LocalQuotient.σ]; exact hs),
      fun _ ha => hi _ ((X.source v).forget_inert ha)⟩
  gens v := ⟨LocalSwitch.liftGen (algebraMap (ZMod p) R)
    (B.generator (MarkedRoot.gen X.source (RingHom.id (ZMod p)) v))⟩
  unram := B.old_unram (pair X M) R (P.family.refine X.source)
    (M.apart X.source (RingHom.id (ZMod p)))
  fixed v hv h₀ h₁ g := by
    exact (congrArg (algebraMap (ZMod p) R)
      (sub_eq_zero.mpr (fixed v hv h₀ h₁ ((X.source v).forget g)))).trans (map_zero _)
  readings half kill := B.readings (pair X M) c eqχ X.joint T half kill h₀ h₁
  good := good
  terms := terms

end ECPoints.Global.Prime.Excision.Weight
#print axioms ECPoints.Global.Prime.Excision.Weight.witness
