import Bridge.PowerReplacementSilentCells
import Bridge.PowerMarkedSite

/-!
# A marked cover by admissible silent cells

The family is built from the actual marked references passing a
deterministic predicate. The only remaining inequalities for the
placement are the splitting tests and the initial load.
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

namespace ConductorBands
variable {J : ConductorBands E m ℓ}
namespace SilentBand

namespace Seed
open ECPoints.Conductor.Primitive ECPoints.Exclusion
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
variable [Fintype G] {odd : 3 ≤ p.val} {hG : IsPGroup p.val G} {T : PrimeSet}
  {C : Subgroup G} {X : ℝ} (ℓ : G →* Sampling.Cyclic p (d+1))
  (hb : ∀ q, bad E p q → q ∈ ({p} ∪ T : PrimeSet))
  (expected : ℕ → ℚ) {n : ℕ} (info : InertiaType ℓ C n d)
  (pick : Seed E p odd hG T C X → Prop)

local notation "R" => rep ℓ hb expected info pick

def coverFamily : SilentCover E p d odd ℓ X where
  ι := Cells ℓ hb expected info pick
  m i := ((R) i).count ℓ
  J i := ((R) i).data ℓ hb expected
  P i := ((R) i).pivot ℓ hb expected info
  a _ := Tame.level p hG
  Y _ := X
  y i := ((R) i).y
  live i := ((R) i).live ℓ hb expected info
  counting i := ((R) i).counting ℓ hb expected

variable {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (cut : ℝ → ℕ)

theorem placed
    (split : ∀ r, pick r → ((data r ℓ hb expected).model r.y odd).tests F (cut X) ({p} ∪ T))
    (size : ∀ r, pick r → ((data r ℓ hb expected).model r.y odd).fits) :
    (coverFamily ℓ hb expected info pick).Placed hG F cut T C 1 where
  cap := cap ℓ hb expected info pick
  split i := split _ (accepted ℓ hb expected info pick i)
  size i := size _ (accepted ℓ hb expected info pick i)
  kind _ := rfl
  anchored i := ((R) i).anchored ℓ hb expected info

theorem contains (r : Seed E p odd hG T C X) (hr : pick r) :
    ∃ i, (coverFamily ℓ hb expected info pick).cell i r.φ :=
  cover ℓ hb expected info pick r hr


def passes (r : Seed E p odd hG T C X) : Prop :=
  ((r.data ℓ hb expected).model r.y odd).tests F (cut X) ({p} ∪ T) ∧
    ((r.data ℓ hb expected).model r.y odd).fits

def selected (odd : 3 ≤ p.val) (hG : IsPGroup p.val G) (X : ℝ) :
    SilentCover E p d odd ℓ X :=
  coverFamily (hG := hG) ℓ hb expected info (passes ℓ hb expected F cut)

theorem fully_placed (odd : 3 ≤ p.val) (hG : IsPGroup p.val G) (X : ℝ) :
    (selected ℓ hb expected info F cut odd hG X).Placed hG F cut T C 1 :=
  placed ℓ hb expected info (passes ℓ hb expected F cut) F cut
    (fun _ h => h.1) (fun _ h => h.2)

theorem covered (r : Seed E p odd hG T C X) (ok : passes ℓ hb expected F cut r) :
    ∃ i, (selected ℓ hb expected info F cut odd hG X).cell i r.φ :=
  contains ℓ hb expected info (passes ℓ hb expected F cut) r ok

end Seed
end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.coverFamily
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.placed
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.fully_placed
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.covered
