import Bridge.PowerReplacementTameLabels

/-!
# The exact marked table on admissible conductor labels

Prime rows retain their stipulated product weights. Conditional on a
row this table counts admissible full generators and arbitrary final
projected labels uniformly. The resulting law on projected tables is
exact, including the unlabelled screen. Comparison with the original
conductor sampling measure is a separate step.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions Selmer.Support
open Assignment (Inputs)
open ECPoints.Conductor ECPoints.Conductor.HaarFinite

namespace ArrayData.MarkLift
variable {G : Type} [CommGroup G] {A : ArrayData E p d m} {ℓ : G →* Sampling.Cyclic p (d+1)}
  (R : A.MarkLift ℓ) (I : Finset Nat.Primes)
variable [Fintype G] (U : PrimeSet) (away : R.Avoids U)

abbrev DrawLabels (q : A.PrimeRow) := ∀ i, ↥(InertiaType.marks U (q i).val (R.sub i))

abbrev Draw := Σ b : A.Body I, R.DrawLabels U b.1

def toFull (away : R.Avoids U) : R.Draw I U ≃ R.Full I :=
  (Equiv.sigmaCongrRight (fun b : A.Body I => R.labelsEquiv U away b.1)).trans
    (Equiv.sigmaEquivProd _ _)

theorem same_body (x : R.Draw I U) : (R.toFull I U away x).1 = x.1 := rfl

theorem same_label (x : R.Draw I U) (i : Fin m) :
    ((R.toFull I U away x).2 i).val = (x.2 i).val := rfl

def table (away : R.Avoids U) (x : R.Draw I U) := R.down I (R.toFull I U away x)

theorem table_label (x : R.Draw I U) (i : Fin m) :
    ((R.table I U away x).1.2 i).val = ℓ (x.2 i).val := rfl

theorem table_value (x : R.Draw I U) (v : ↥(A.domain I x.1.1)) :
    (R.table I U away x).2 v = x.1.2 v := rfl

def drawLaw (x : R.Draw I U) : ℚ :=
  (∏ i, (R.levels.band i).ω (x.1.1 i).val) /
    Fintype.card (R.DrawLabels U x.1.1) / Fintype.card (Inputs p d (A.domain I x.1.1))

theorem draw_weight (x : R.Draw I U) :
    R.drawLaw I U x = R.law I (R.toFull I U away x) := by
  rw [drawLaw,← R.primeWeight_eq,Fintype.card_congr (R.labelsEquiv U away x.1.1)]
  rfl

theorem draw_mass (P : R.Full I → Prop) :
    mass (R.drawLaw I U) (fun x => P (R.toFull I U away x)) = mass (R.law I) P := by
  unfold mass
  apply Fintype.sum_equiv (R.toFull I U away)
  intro x
  rw [R.draw_weight I U away x]

theorem draw_push (P : A.Marked I → Prop) :
    mass (R.drawLaw I U) (fun x => P (R.table I U away x)) = mass (A.markedWeight I) P :=
  (R.draw_mass I U away (fun y => P (R.down I y))).trans (R.push I P)

include away in
theorem draw_prime (hI : I ⊆ A.base.kept) (P : A.PrimeRow → Prop) :
    mass (R.drawLaw I U) (fun x => P x.1.1) = mass A.primeWeight P :=
  (R.draw_mass I U away (fun y => P y.1.1)).trans (R.prime I hI P)

end ArrayData.MarkLift
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.toFull
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.draw_push
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.draw_prime
