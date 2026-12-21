import Bridge.PrimeWeightMatrix
import Bridge.PrimeWeightEndpoint

/-!
# Weighted endpoint on a finite arithmetic record
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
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

variable [DecidableEq S] [Fintype S] [FiniteDimensional (ZMod p) R]
  {T : ScalarRealization.Data X.full ((D.χ L).comp X.π) N X.O}
  {E : Diagram X.full ((Jet.L c (dir X M B R)).comp X.π) N X.O}
  {u : S → ι → W}
  (fixed : Fixed X M B) (pos : E.AtFixed (s := X.joint) u old)
  (h₀ : Cyclotomic.Pair.Normalized X.joint T (pair X M).first)
  (h₁ : Cyclotomic.Pair.Normalized X.joint T (pair X M).second)

  [Fintype ι] [DecidableEq ι] [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  [Module (ZMod p) V] {f₀ : Translation.Form (ZMod p) V}
  {L₀ : Λ →* Module.End (ZMod p) V} (red : JetReduction c X.π f₀ L₀)
  (G : Diagram X.full L₀ N X.O)
  [Finite R] [Module.Free R W] [Module.Finite R W]
  (charts : Chart.Family red.jet (JetRing.m red.ρ.toRingHom)
    (Jet.form f) ((Jet.chi c).comp X.π) f₀ ((D.χ L).comp X.π) E G)

include fixed pos r h₀ h₁ in
theorem endpoint [∀ v, FiniteDimensional (ZMod p) (HAt X.full L₀ X.O v)]
    (odd : (2 : ZMod p) ≠ 0)
    (units : ∀ a, red.ρ a ≠ 0 → IsUnit a)
    (nondeg : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0)
    (dims : ∀ v, Module.finrank (ZMod p) (HAt X.full L₀ X.O v) ≤
      2 * Module.finrank (ZMod p) (positiveAt G v))
    (dual : ∀ v, PlaceDual (L := L₀) f₀ T v)
    (pt : CompactDuality X.full L₀ N X.O f₀ T.base)
    (globalDual : GlobalDuality X.full L₀ N X.O f₀ T.base)
    (topDual : ContinuousTail.TopDuality G)
    (cd : charts.residualTail.FieldCD)
    (basis : GlobalBasis G (globalColumns (s := X.joint) red)) :
    letI := JetRing.maximal_alg red.ρ
    Endpoint E (Jet.form f) T (JetRing.m red.ρ.toRingHom)
      (fun i g => Jet.incl R (c.x (X.π g) i)) (target P eqχ odd B.a) := by
  let J := witness X M B eqχ r fixed pos h₀ h₁
    (fun v => (charts v).good) (fun v => (charts v).terms)
  let := JetRing.maximal_alg red.ρ
  rw [← matrix X M B eqχ r fixed pos h₀ h₁
    (fun v => (charts v).good) (fun v => (charts v).terms) odd]
  exact Witness.endpoint (A := B.sites) (H := X.full) (O := X.O)
    (s := B.square X.joint) (D := D) (L := L) (T := T) (E := E)
    (dir := dir X M B R) (u := correct A c old u) (old := old) (c := c)
    red G J charts odd units X.onto nondeg dims dual pt
    globalDual topDual cd basis

end ECPoints.Global.Prime.Excision.Weight
#print axioms ECPoints.Global.Prime.Excision.Weight.endpoint
