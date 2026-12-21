import Bridge.PowerReplacementOrder

/-!
# Building an array from unprojected inertia strata

Full cyclic orders cut out the admissible primes before drawing
generator labels. The projection influences only the inertial
direction visible to the selected character.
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

variable {G : Type} [CommGroup G] {ℓ : G →* Sampling.Cyclic p (d+1)}

structure Stratum (E : WeierstrassCurve ℚ) [E.IsElliptic] (m : ℕ)
    (ℓ : G →* Sampling.Cyclic p (d+1)) where
  base : Assignment E p d
  band : Fin m → Split.Band
  sub : Fin m → Subgroup G
  h : Fin m → ℕ
  n : Fin m → ℕ
  info : ∀ i, InertiaType ℓ (sub i) (h i) (n i)
  good : ∀ i, ∀ q ∈ (band i).primes, ¬ bad E p q
  nn : ∀ i, ∀ q ∈ (band i).primes, 0 ≤ (band i).ω q
  positive : ∀ i, 0 < (band i).mass (Split.lower E p (h i))
  disjoint : ∀ i j, i ≠ j → Disjoint (band i).primes (band j).primes
  fresh : ∀ i, Disjoint (band i).primes base.kept

namespace Stratum
variable (J : Stratum E m ℓ)

def data : ArrayData E p d m where
  base := J.base
  panel i := (J.band i).panel E p d (J.h i) (J.n i)
    (J.info i).small (J.info i).le (J.good i) (J.nn i) (J.positive i)
  disjoint i j h := (J.disjoint i j h).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  fresh i := (J.fresh i).mono_left (Finset.filter_subset _ _)

def markLift : J.data.MarkLift ℓ where
  levels := ⟨J.h,J.band,fun i => (J.info i).le,fun _ => rfl,J.good⟩
  sub := J.sub
  info := J.info

end Stratum

namespace ArrayData.MarkLift
variable {A : ArrayData E p d m} (R : A.MarkLift ℓ)

theorem eligible_eq (i : Fin m) :
    (A.panel i).band.eligible (A.panel i).K =
      (R.levels.band i).eligible (Split.lower E p (R.levels.h i)) := by
  rw [R.levels.cut]
  exact (R.levels.band i).narrow_eligible (R.levels.h i) (A.panel i).n
    (R.levels.good i) (R.levels.le i)

theorem eligible_iff (i : Fin m) (v : Nat.Primes) :
    v ∈ (A.panel i).band.eligible (A.panel i).K ↔
      v ∈ (R.levels.band i).primes ∧ width E p v = 2 ∧ Nat.card (R.sub i) ∣ v.val - 1 := by
  rw [R.eligible_eq i,Split.Band.eligible,Finset.mem_filter]
  by_cases hv : v ∈ (R.levels.band i).primes
  · have ne := fun h : v = p => R.levels.good i v hv (.inl h)
    have hg : Ramification.Good E v := by_contra fun h => R.levels.good i v hv (.inr h)
    rw [Split.lower_iff E p (R.levels.h i) v ne hg,(R.info i).order]
  · simp [hv]

theorem primeWeight_eq (q : A.PrimeRow) :
    A.primeWeight q = ∏ i, (R.levels.band i).ω (q i).val := by
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (congrArg (fun J : Split.Band => J.ω (q i).val) (R.levels.cut i)).trans rfl

end ArrayData.MarkLift
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Stratum.markLift
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.eligible_iff
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.primeWeight_eq
