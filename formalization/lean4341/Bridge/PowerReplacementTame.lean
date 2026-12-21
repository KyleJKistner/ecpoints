import Bridge.PowerReplacementLiftAction
import Bridge.PowerLocalCyclicLabels
import Bridge.HaarFiniteTameRead

/-!
# Conductor coordinates on full inertia markings

Use exactly the residue-unit generator defining the conductor sample.
Comparison of reads determines the full inertial restriction away from p.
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

namespace Orientation
def conductor : Orientation := ⟨primeUnitGen,primeUnitGen_mem_zpowers⟩

variable {G : Type} [CommGroup G] (q : Nat.Primes) (g : G) (ok : orderOf g ∣ q.val-1)

theorem read_factor : Tame.read (conductor.factor q g ok) q = g := by
  rw [Tame.read, factor, MonoidHom.comp_apply, Tame.lift_apply]
  exact conductor.direct_apply q g ok

variable [Fintype G]

theorem direct_eq_primeHom :
    conductor.direct q g ok = (primeHomEquiv G q).symm ⟨g,ok⟩ :=
  conductor.direct_eq q g ok _ (congrArg Subtype.val
    ((primeHomEquiv G q).apply_symm_apply ⟨g,ok⟩))

theorem factor_eq_single {S : PrimeSet} {X : ℝ}
    (x : Tame.Sample G S X) (v : ↥x.1.val.primeFactors) :
    conductor.factor (Tame.prime v) (x.2 v).val (Tame.data x v).2 = Tame.single x v := by
  rw [factor, direct_eq_primeHom]
  rfl

theorem inertia_of_read {f : GQ →* G} (lc : IsLocallyConstant f)
    (ne : q ≠ p) (hG : IsPGroup p.val G) (hr : Tame.read f q = g) :
    ∀ i ∈ North.inertia q, f (North.loc q i) = conductor.factor q g ok (North.loc q i) :=
  Tame.same_on_inertia p q ne hG lc (conductor.factor_lc q g ok)
    (hr.trans (read_factor q g ok).symm)

end Orientation

namespace ArrayData.MarkLift
variable {G : Type} [CommGroup G] {A : ArrayData E p d m} {ℓ : G →* Sampling.Cyclic p (d+1)}
  (R : A.MarkLift ℓ) (I : Finset Nat.Primes)
variable (x : R.Full I)

theorem factor_read (i : Fin m) :
    Tame.read (R.factor Orientation.conductor I x i) (R.place I x i) = (x.2 i).val :=
  Orientation.read_factor _ _ _

theorem factor_read_projected (i : Fin m) :
    Tame.read (A.factorAt Orientation.conductor (R.down I x).1 i) (R.place I x i) =
      ℓ (x.2 i).val := Orientation.read_factor _ _ _

end ArrayData.MarkLift
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Orientation.direct_eq_primeHom
#print axioms ECPoints.PowerLocal.Replacement.Orientation.factor_eq_single
#print axioms ECPoints.PowerLocal.Replacement.Orientation.inertia_of_read
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.factor_read_projected
