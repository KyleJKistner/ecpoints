import Bridge.PowerReplacementSilentSites

/-!
# Recovering the full conductor pair

Use the projected character only to identify the selected primes.
The actual inertia reads recover their full generator lifts, followed
by the distinct silent prime and its own full generator.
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
variable (P : J.SilentBand) [Fintype G] {a : ℕ} {Y : ℝ}
  (y : Tame.Coordinates p a G Y) (odd : 3 ≤ p.val)
variable (x : P.Draw y odd)
local notation "A₀" => RankStratum.A (J.model y odd)
local notation "R₀" => J.lift y odd
local notation "D₀" => Orientation.conductor
local notation "q₀" => Subtype.val (Prod.fst (Prod.snd x))
local notation "v₀" => ArrayData.place (A₀) (P.core y odd x)

variable {x} {x' : P.Draw y odd}

theorem core_eq (he : P.assembled y odd x = P.assembled y odd x') :
    P.core y odd x = P.core y odd x' := by
  have h := P.site_match y odd x
  rw [he] at h
  exact h.core_eq (P.site_match y odd x')

theorem silent_eq (he : P.assembled y odd x = P.assembled y odd x') :
    x.2.1.val = x'.2.1.val := by
  have eq := P.core_eq y odd he
  by_contra hn
  have miss : x.2.1.val ∉ Set.range ((J.model y odd).A.place (P.core y odd x')) := by
    rw [← eq]
    exact P.pivot_out y odd x
  apply P.pivot_nontrivial x.2
  rw [← P.silent_read y odd x,he,Tame.read]
  exact (P.off y odd x' miss hn _ (Tame.lift_mem _)).trans
    (Removed.old_blank _ _ (P.pivot_ne y odd x) (P.inside_at x.2) (Tame.lift_mem _))

theorem injective : Function.Injective (P.assembled y odd) := by
  intro x x' he
  have ec := P.core_eq y odd he
  have ep := P.silent_eq y odd he
  refine Prod.ext (Prod.ext (congrArg (fun c : (J.model y odd).A.Core => c.1) ec) ?_) (Prod.ext (Subtype.ext ep) ?_)
  · funext i
    refine Subtype.ext ((P.slot_read y odd x i).symm.trans (Eq.trans ?_ (P.slot_read y odd x' i)))
    exact congrArg₂ Tame.read he (congrArg (fun c => (J.model y odd).A.place c i) ec)
  · exact Subtype.ext ((P.silent_read y odd x).symm.trans
      ((congrArg₂ Tame.read he ep).trans (P.silent_read y odd x')))

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.injective
