import Bridge.PowerReplacementSilentSeed

/-!
# All independent redraws are admitted by the conductor cutoff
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
variable [Fintype G] {odd : 3 ≤ p.val} {hG : IsPGroup p.val G} {T : PrimeSet}
  {C : Subgroup G} {X : ℝ} (r : Seed E p odd hG T C X)
  (ℓ : G →* Sampling.Cyclic p (d+1))
  (hb : ∀ q, bad E p q → q ∈ ({p} ∪ T : PrimeSet))
  (expected : ℕ → ℚ) {n : ℕ} (info : InertiaType ℓ C n d)

local notation "P₁" => pivot r ℓ hb expected info
local notation "J₁" => data r ℓ hb expected

theorem fits (z : (P₁).Draw r.y odd) :
    ((P₁).charge r.y odd z : ℝ) ≤ X := by
  apply (P₁).fits r.y odd (r.draw ℓ hb expected info) T
    (r.used ℓ hb expected info) r.silent.budget z
  · intro i
    have ha := (J₁).place_inside r.y odd ((P₁).core r.y odd z) i
    have hz := (mem_region p T X (Selection.index E ℓ T X r.t i).val _).mp ha
    have hx := (mem_region p T X (Selection.index E ℓ T X r.t i).val _).mp
      (Selection.belongs E ℓ T X r.t i)
    exact interval_ratio hz.1 hx.1
  · exact interval_ratio ((r.first ℓ hb expected info).slot z.2).1
      (Box.occupant_spec X r.t r.silent.first).2

theorem live : (P₁).Live r.y odd X :=
  (P₁).live_of_witness r.y odd (r.draw ℓ hb expected info) r.φ
    (r.original ℓ hb expected info) (r.fits ℓ hb expected info)

end Seed

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.live
