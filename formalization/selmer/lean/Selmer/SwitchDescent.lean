import Selmer.SwitchBasis
import Selmer.Surj
/-!
# A marked switch under ordinary field duality and inertia descent

The old classes can be supplied directly by Columns.classes_ofModel.
Neither the Selmer basis of the enlarged diagram nor surjectivity on
second cohomology is given as input.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ActionSwitch.Sources.Origin
open KummerAction LocalQuotient Frobenius Boundary CochainLift OldPrimes
  DualNumber TrivSqZeroExt ContinuousFibre ResidualRows ProjectiveTables Matrix
open scoped Selmer.Pairing

variable {k : Type} {F R Γ Λ S W V ι Δ S₀ : Type*}
  [Field k] [Group Γ] [Group Λ] [Group Δ] [Field F]
  [CommRing R] [StarRing R] [AddCommGroup W] [Module R W]
  {f : Translation.Form R W}
  {N : Λ → Filter Λ} {N₀ : Δ → Filter Δ} {A₀ : Sites Δ S₀}
  {O₀ : ∀ v, A₀.D v → Filter (A₀.D v)} {Lold : Δ →* Module.End R W}
  {C : Diagram A₀ Lold N₀ O₀} {χ : Δ →* R}
  {A : Sites Γ S} {old : Finset S} {c : Cochain f Γ ι} {X : Sources k A N}
  (Y : Origin X c C χ)
  [Algebra k R] [StarRing k] [TrivialStar k] [AddCommGroup V] [Module k V]
  {f₀ : Translation.Form k V} {L₀ : Λ →* Module.End k V} (red : JetReduction c X.π f₀ L₀)
  [Finite R] [Finite W] [Finite k] [FiniteDimensional k R] [Module.Free R W] [Module.Finite R W]
  [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
  {D : Roots k F} {L : Γ →* (F →+* F)}
  {B : KummerAction.Places D L A old} (M : MarkedRoots B)
  (eqχ : c.χ = D.cyclo L (algebraMap k R))
  (units : ∀ a, red.ρ a ≠ 0 → IsUnit a)
  (res : Residue red old) (lost : Y.Lost)
  (matchAt : ∀ v, v ∉ old → v ≠ A.q₀ → v ≠ A.q₁ → M.MatchAt v)

variable {T : ScalarRealization.Data X.full ((D.χ L).comp X.π) N X.O}
  {E : Diagram X.full
    ((Jet.L c (Y.input red M eqχ units res lost matchAt).dir).comp X.π) N X.O}
  (G : Diagram X.full L₀ N X.O)
  (U : Y.LocalLift E old)
  (charts : Chart.Family red.jet (JetRing.m red.ρ.toRingHom)
    (Jet.form f) ((Jet.chi c).comp X.π) f₀ ((D.χ L).comp X.π) E G)
  (inv : (Y.input red M eqχ units res lost matchAt).Invariants X.joint T)


open ResidualSplitting

variable {Lbase : Δ →* Module.End k V} {C₀ : Diagram A₀ Lbase N₀ O₀}
  (base : Chart.Family red.p (RingHom.ker red.ρ.toRingHom) f χ f₀
    (red.ρ.toMonoidHom.comp χ) C C₀)
  (one : Classes (RingHom.ker red.ρ.toRingHom) C.differential₀ C.differential₁ Y.x.linear)
  (desc : OldContinuous.Descent C₀ G Y.π)


include desc base one in
set_option maxHeartbeats 3200000 in
theorem identify_of_descent [∀ v, FiniteDimensional k (HAt X.full L₀ X.O v)]
    (odd : (2 : k) ≠ 0)
    (nondeg : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0)
    (dims : ∀ v, Module.finrank k (HAt X.full L₀ X.O v) ≤
      2 * Module.finrank k (positiveAt G v))
    (dual : ∀ v, PlaceDual (L := L₀) f₀ T v)
    (pt : CompactDuality X.full L₀ N X.O f₀ T.base)
    (globalDual : GlobalDuality X.full L₀ N X.O f₀ T.base)
    (topDual : ContinuousTail.TopDuality G)
    (cd : charts.residualTail.FieldCD) :
    let J := Y.presentationData red M eqχ units res lost matchAt G U charts inv
    letI := JetRing.maximal_alg red.ρ
    Identified (JetRing.m red.ρ.toRingHom) (JetRing.half k R)
      E.differential₀ E.differential₁ charts.tail.g charts.tail.d J.columns
      J.data.cups (target B eqχ odd) := by

  letI := finite_of_places X.full L₀ X.O
  have basis := Y.descended red M eqχ units res lost matchAt G U charts inv
    base one desc nondeg
  have surj := ContinuousTail.surjective_of_mark G red X.onto
    ((Y.input red M eqχ units res lost matchAt).marks_ok A.q₀ (Or.inl rfl)).1 topDual
  exact Y.identify red M eqχ units res lost matchAt G U charts inv odd nondeg
    (dimension_of_places G dims) (nondegenerate_of_places f₀ T dual)
    pt globalDual basis cd surj

end Selmer.ActionSwitch.Sources.Origin

#print axioms Selmer.ActionSwitch.Sources.Origin.identify_of_descent
