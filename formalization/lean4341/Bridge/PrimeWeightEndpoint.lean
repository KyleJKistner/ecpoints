import Bridge.PrimeWeightResidual

/-!
# Weighted endpoint from cohomology

This combines the preparation in Selmer.SwitchIdentification and the
small-support endpoint of Selmer.MixedExcisionMarked using the changed
generator on the finite recording only.
-/
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.Weight
open Selmer Cyclotomic KummerAction Frobenius Boundary Inflation CochainLift OldPrimes
  DualNumber TrivSqZeroExt ContinuousFibre ResidualRows ProjectiveTables Primitive
open Matrix Reduction ResidualSplitting Selmer.ActionSwitch Filter
open scoped Selmer.Pairing

variable {k : Type} {F R Γ Λ S W V ι : Type*} [Field k] [Field F] [Group Γ] [Group Λ]
  [CommRing R] [StarRing R] [Algebra k R] [AddCommGroup W] [Module R W]
  {f : Translation.Form R W} {c : Cochain f Γ ι} {D : Roots k F}
  {L : Γ →* (F →+* F)} {A : Sites Γ S} {H : Sites Λ S}
  {old : Finset S} [DecidableEq S] [Fintype S] {N : Λ → Filter Λ} {O : ∀ v, H.D v → Filter (H.D v)}
  [FiniteDimensional k R]
  {s : Square H A}
  {T : ScalarRealization.Data H ((D.χ L).comp s.π) N O}
  {dir : Direction Γ R} {E : Diagram H ((Jet.L c dir).comp s.π) N O}
  {u : S → ι → W}


namespace Witness

variable [Fintype ι] [DecidableEq ι] [StarRing k] [TrivialStar k]
  [AddCommGroup V] [Module k V] {f₀ : Translation.Form k V}
  {L₀ : Λ →* Module.End k V} (red : JetReduction c s.π f₀ L₀)
  (G : Diagram H L₀ N O) (J : Witness s T E old u)
  [Finite R] [Finite W] [Finite k] [Module.Free R W] [Module.Finite R W]
  (charts : Chart.Family red.jet (JetRing.m red.ρ.toRingHom)
    (Jet.form f) ((Jet.chi c).comp s.π) f₀ ((D.χ L).comp s.π) E G)

theorem endpoint [∀ v, FiniteDimensional k (HAt H L₀ O v)]
    (odd : (2 : k) ≠ 0)
    (units : ∀ a, red.ρ a ≠ 0 → IsUnit a)
    (onto : Function.Surjective s.π)
    (nondeg : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0)
    (dims : ∀ v, Module.finrank k (HAt H L₀ O v) ≤
      2 * Module.finrank k (positiveAt G v))
    (dual : ∀ v, PlaceDual (L := L₀) f₀ T v)
    (pt : CompactDuality H L₀ N O f₀ T.base)
    (globalDual : GlobalDuality H L₀ N O f₀ T.base)
    (topDual : ContinuousTail.TopDuality G)
    (cd : charts.residualTail.FieldCD)
    (basis : GlobalBasis G (globalColumns red)) :
    letI := JetRing.maximal_alg red.ρ
    Endpoint E (Jet.form f) T (JetRing.m red.ρ.toRingHom)
      (fun i g => Jet.incl R (c.x (s.π g) i)) (J.result (JetRing.half_spec R odd)) := by
  let := JetRing.maximal_alg red.ρ
  refine ⟨charts.tail,J.columns,(Jet.chi c).comp s.π,J.good,
    Cyclotomic.Pair.descends c J.cyclo s T,
    (fun g => Jet.sim c dir J.real (s.π g)),?_,?_,?_⟩
  · ext g
    · change c.χ (s.π g) = algebraMap k R ((D.χ L) (s.π g))
      rw [J.cyclo]
      rfl
    · rfl
  · intro i
    exact congrArg Prod.fst (E.reprs u J.contains i)
  let := finite_of_places H L₀ O
  have surj := ContinuousTail.surjective_of_mark G red onto
    (J.marks A.q₀ (Or.inl rfl)).1 topDual
  have hχ : ∀ g, c.χ (s.π g) = algebraMap k R (((D.χ L).comp s.π) g) := by
    rw [J.cyclo]
    exact fun _ => rfl
  have tateDual := localDuality_of_nondegenerate G.action T.base_descends (red.sim hχ)
    (nondegenerate_of_places f₀ T dual)
  have frame := half_of_dimension G (dimension_of_places G dims)
  let := JetRing.finite R
  let : ∀ v, Module.Free R[ε] (charts.tail.U v) := charts.free
  let : ∀ v, Module.Finite R[ε] (charts.tail.U v) := charts.finite
  have nil := JetRing.nilpotent_of_units (ρ := red.ρ.toRingHom) units
  have ker := red.jet_iff (red.smul_of_pair nondeg) nil
  have high := charts.tail.aboveTwo_of_field charts.residualTail red.onto ker
    (red.action dir) (fun v => (charts v).red) (fun v => (charts v).onto) nil cd
  have h₂ := charts.tail.onto_of_pt G red.onto ker (red.action dir) surj
  exact from_ordinary red G J (fun v => (charts v).low) charts.tail
    odd units onto nondeg (fun v => (charts v).positive) (fun v => (charts v).good₀)
    (fun v => (charts v).erase) (fun v => (charts v).compare)
    frame tateDual pt globalDual basis charts.degree2 high h₂

end Witness
end ECPoints.Global.Prime.Excision.Weight
#print axioms ECPoints.Global.Prime.Excision.Weight.Witness.endpoint
