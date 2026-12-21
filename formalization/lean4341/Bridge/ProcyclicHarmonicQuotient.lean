import Bridge.CurveField
import Bridge.ProcyclicHarmonicChebot

/-!
# Log density for events in finite representations of Gℚ
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter Finset
open scoped Topology Classical


open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Curve.Record

variable {B : Type} [Group B] (ρ : GQ →* B) (hρ : IsLocallyConstant ρ)

include hρ in
theorem cut_apply (g : GQ) :
    cutAut ρ hρ (ρ.rangeRestrict g) =
      let _ := (cut_galois ρ hρ).2
      g.restrictNormal (cut ρ) := by
  let _ := (cut_galois ρ hρ).2
  let U := closedKernel ρ hρ
  let _ : U.toSubgroup.Normal := inferInstanceAs ρ.ker.Normal
  have h : (QuotientGroup.quotientKerEquivRange ρ).symm (ρ.rangeRestrict g) =
      QuotientGroup.mk' ρ.ker g :=
    by
      apply (QuotientGroup.quotientKerEquivRange ρ).injective
      rw [MulEquiv.apply_symm_apply]
      exact Subtype.ext rfl
  exact congrArg (InfiniteGalois.normalAutEquivQuotient U) h

omit [Group B] in
theorem portion_equiv {D : Type*} (f : B ≃ D) (P : B → Prop) (Q : D → Prop)
    (he : ∀ b, P b ↔ Q (f b)) :
    portionOf P = portionOf Q := by
  rw [portionOf,portionOf,Nat.card_congr (f.subtypeEquiv he),Nat.card_congr f]


def Frob (q : Nat.Primes) : GQ := loc q (frob q)

include hρ in
theorem quotient (R : ρ.range → Prop) (hr : Stable R) :
    LogDensity (charge (fun q => R (ρ.rangeRestrict (Frob q)))) (portionOf R) := by
  let _ := (cut_galois ρ hρ).1
  let _ := (cut_galois ρ hρ).2
  let _ : NumberField (cut ρ) := NumberField.of_module_finite ℚ _
  let f := cutAut ρ hρ
  let P := fun g : Gal((cut ρ)/ℚ) => R (f.symm g)
  have hp : Stable P := by
    intro x g
    unfold P
    simp only [map_mul,map_inv]
    exact hr _ _
  have hp' : ∀ x, R x ↔ P (f x) := fun x =>
    by unfold P; rw [MulEquiv.symm_apply_apply]
  rw [portion_equiv f.toEquiv R P hp']
  refine (fixed (cut ρ) P hp).congr (Eventually.of_forall fun q => ?_)
  have h : f (ρ.rangeRestrict (Frob q)) = atPrime (cut ρ) q := cut_apply ρ hρ _
  simp only [charge,← h,← hp']

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.cut_apply
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.portion_equiv
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.quotient
