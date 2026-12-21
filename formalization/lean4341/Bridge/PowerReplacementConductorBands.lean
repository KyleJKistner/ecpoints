import Bridge.PowerReplacementActualSites
import Bridge.PowerReplacementFixedBase
import Bridge.PowerResampleStrata

/-!
# Rank strata built from full conductor bands

The reference record fixes wild and retained data. All primes in
the bands are deleted before constructing the baseline. The old
active and bad sites all receive free labels in the model.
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
open ECPoints.Statement
attribute [local instance] isGalois_fixedField
variable {G : Type} [CommGroup G] {ℓ : G →* Sampling.Cyclic p (d+1)}

structure ConductorBands (E : WeierstrassCurve ℚ) [E.IsElliptic] (m : ℕ)
    (ℓ : G →* Sampling.Cyclic p (d+1)) where
  T : PrimeSet
  band : Fin m → Split.Band
  sub : Fin m → Subgroup G
  h : Fin m → ℕ
  n : Fin m → ℕ
  info : ∀ i, InertiaType ℓ (sub i) (h i) (n i)
  good : ∀ i, ∀ q ∈ (band i).primes, ¬ bad E p q
  nn : ∀ i, ∀ q ∈ (band i).primes, 0 ≤ (band i).ω q
  positive : ∀ i, 0 < (band i).mass (Split.lower E p (h i))
  disjoint : ∀ i j, i ≠ j → Disjoint (band i).primes (band j).primes
  inside : ∀ i, (band i).primes ⊆ T

namespace ConductorBands
variable (J : ConductorBands E m ℓ) [Fintype G] {a : ℕ} {Y : ℝ}
  (y : Tame.Coordinates p a G Y) (odd : 3 ≤ p.val)

def stratum : Stratum E m ℓ where
  base := Removed.assignment ℓ J.T y E odd
  band := J.band
  sub := J.sub
  h := J.h
  n := J.n
  info := J.info
  good := J.good
  nn := J.nn
  positive := J.positive
  disjoint := J.disjoint
  fresh i := Removed.away_band ℓ J.T y E odd _ (J.inside i) (J.good i)

def model : RankStratum E p d where
  m := m
  A := (J.stratum y odd).data
  full := (J.stratum y odd).markLift.levels
  I := (J.stratum y odd).base.kept
  subset := Finset.Subset.refl _
  D := Orientation.conductor
  B := Removed.divisor J.T y
  ram := Removed.ram ℓ J.T y

abbrev lift : (J.model y odd).A.MarkLift ℓ := (J.stratum y odd).markLift

variable (c : (J.model y odd).A.Core)

theorem place_inside (i : Fin m) : (J.model y odd).A.place c i ∈ (J.band i).primes :=
  (((J.lift y odd).eligible_iff i _).mp (c.1 i).property).1

theorem place_deleted (i : Fin m) : (J.model y odd).A.place c i ∈ J.T :=
  J.inside i (J.place_inside y odd c i)

theorem place_wide (i : Fin m) : width E p ((J.model y odd).A.place c i) = 2 :=
  (((J.lift y odd).eligible_iff i _).mp (c.1 i).property).2.1

variable {X : ℝ} (φ : ↥(MarkedSpace G X))

def Kind : Prop :=
  ∀ i, Marked.inertiaImage (galEquiv φ.val) ((J.model y odd).A.place c i) = J.sub i

theorem found (kind : J.Kind y odd c φ) :
    (J.lift y odd).Found φ ((J.model y odd).A.place c) :=
  ⟨J.place_inside y odd c,J.place_wide y odd c,kind⟩

end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.model
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.found
