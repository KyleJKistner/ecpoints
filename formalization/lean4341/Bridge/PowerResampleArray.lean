import Bridge.PowerResamplePlan
import Bridge.PowerReplacementWitness

/-!
# Resampling on the actual set of marked primes

Reindexing a marked vector by its actual sites preserves the whole
stopped moment, including the screen. This lets the original sample
pay for a screen failure before replacing its labels.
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

namespace ArrayData
variable (A : ArrayData E p d m) (D : Orientation)
variable (I : Finset Nat.Primes)
open Assignment (Inputs)


variable (B : ℕ) {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℕ)

def rankModel : Resample.RankModel where
  D := A.Core
  L := A.Values I
  b := A.coreWeight
  pos := Resample.product_nonneg A.primeWeight A.prime_nonneg
  retain := fun c => ¬A.screen B F T c.1
  height := fun c z => A.markedRank D I ⟨c,z⟩

theorem rankModel_weight (x : A.Marked I) :
    Resample.flatWeight (L := (A.rankModel D I B F T).L)
      (A.rankModel D I B F T).b x = A.markedWeight I x := rfl

theorem rankModel_moment (hI : I ⊆ A.base.kept) :
    (A.rankModel D I B F T).moment 2 =
      moment (A.law I) (A.profileRank D I) (fun x => A.screen B F T (A.read I x)) := by
  unfold Resample.RankModel.moment moment
  rw [← Equiv.sum_comp (A.toSurvey I hI), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun z _ => ?_
  let x : A.Marked I := ⟨c,z⟩
  have hr : A.profileRank D I (A.toSurvey I hI x) = A.markedRank D I x :=
    congrArg Assignment.rank (A.identify D I hI x.1 x.2)
  have hw : A.law I (A.toSurvey I hI x) = A.markedWeight I x :=
    (A.rearrange_weight I (A.Values I) (A.packetAt I hI) x).symm
  rw [OneClass.potential,hr,hw]
  rfl

theorem rankModel_bound (hI : I ⊆ A.base.kept)
    (prof : moment (A.law I) (A.profileRank D I) (fun x => A.screen B F T (A.read I x)) ≤
      (A.multiplier I + 11/2) * (∑ q, A.primeWeight q))
    (room : A.base.load I ≤ A.credit) :
    (A.rankModel D I B F T).moment 2 ≤ (13/2) * (∑ q, A.primeWeight q) := by
  rw [A.rankModel_moment D I B F T hI]
  exact prof.trans (mul_le_mul_of_nonneg_right
    (by linarith only [A.sufficient I room]) A.total_pos.le)

end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.rankModel_moment
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.rankModel_bound
