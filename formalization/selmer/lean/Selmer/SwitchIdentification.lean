import Selmer.SwitchResidual
import Selmer.LocalCharts
import Selmer.ContinuousTailField

/-!
# The continuous arithmetic identification from field cohomology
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

variable [Fintype S] {N : Λ → Filter Λ} {O : ∀ v, H.D v → Filter (H.D v)}
  [FiniteDimensional k R]
  {P : Record D L A c old} {s : Square H A}
  {T : ScalarRealization.Data H ((D.χ L).comp s.π) N O}
  {E : Diagram H ((Jet.L c P.dir).comp s.π) N O}
  {u : S → ι → W}


variable [Fintype ι] [DecidableEq ι] [StarRing k] [TrivialStar k]
  [AddCommGroup V] [Module k V] {f₀ : Translation.Form k V}
  {L₀ : Λ →* Module.End k V} (red : JetReduction c s.π f₀ L₀)
  (G : Diagram H L₀ N O)

variable [Finite R] [Finite W] (u : S → ι → W)
  (charts : Chart.Family red.jet (JetRing.m red.ρ.toRingHom)
    (Jet.form f) ((Jet.chi c).comp s.π) f₀ ((D.χ L).comp s.π) E G)
  (units : ∀ a, red.ρ a ≠ 0 → IsUnit a) (res : P.OldResidual red)
  (gl : LC₁ N s.π) (ll : ∀ v, LC₁ (O v) (s.r v))
  (pos : E.AtFixed u old) (inv : P.Invariants s T)

def build : Prepared P s T E (P.correction u) where
  gl := gl
  ll := ll
  pos := by
    intro v hv h₀ h₁ i
    simpa only [Square.pos, Record.correction, if_neg hv] using pos v hv h₀ h₁ i
  ho := P.old_ok red u units res
  inv := inv
  good v := (charts v).good
  terms v := (charts v).terms


variable [Finite k] [Module.Free R W] [Module.Finite R W] {ιloc : Type*} [Fintype ιloc]

set_option maxHeartbeats 2200000 in
/-- Duality, dimension and the global basis are taken over the field.
The old lifted cochains and the local positive charts carry additional
exactness requirements over the coefficient rings. -/
theorem identify
    (odd : (2 : k) ≠ 0) (onto : Function.Surjective s.π)
    (nondeg : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0)
    (frame : Half H L₀ O (plus G) ιloc)
    (tateDual : LocalDuality H L₀ O f₀ T.base)
    (pt : CompactDuality H L₀ N O f₀ T.base)
    (globalDual : GlobalDuality H L₀ N O f₀ T.base)
    (basis : GlobalBasis G (globalColumns red))
    (cd : charts.residualTail.FieldCD)
    (surj : Function.Surjective (ContinuousTail.restrictionH2 G)) :
    let J := build red G u charts units res gl ll pos inv
    letI := JetRing.maximal_alg red.ρ
    Identified (JetRing.m red.ρ.toRingHom) (JetRing.half k R)
      E.differential₀ E.differential₁ charts.tail.g charts.tail.d J.columns
      J.data.cups (J.matrix (JetRing.half_spec R odd)) := by
  letI := JetRing.maximal_alg red.ρ
  letI := JetRing.finite R
  letI : ∀ v, Module.Free R[ε] (charts.tail.U v) := charts.free
  letI : ∀ v, Module.Finite R[ε] (charts.tail.U v) := charts.finite
  have nil := JetRing.nilpotent_of_units (ρ := red.ρ.toRingHom) units
  have ker := red.jet_iff (red.smul_of_pair nondeg) nil
  have high := charts.tail.aboveTwo_of_field charts.residualTail red.onto ker
    (red.action P.dir) (fun v => (charts v).red) (fun v => (charts v).onto) nil cd
  have h₂ := charts.tail.onto_of_pt G red.onto ker (red.action P.dir) surj
  let J := build red G u charts units res gl ll pos inv
  exact Prepared.from_ordinary red G J (fun v => (charts v).low) charts.tail
    odd units onto nondeg (fun v => (charts v).positive) (fun v => (charts v).good₀)
    (fun v => (charts v).erase) (fun v => (charts v).compare)
    frame tateDual pt globalDual basis charts.degree2 high h₂

end Selmer.ActionSwitch
#print axioms Selmer.ActionSwitch.build
#print axioms Selmer.ActionSwitch.identify

