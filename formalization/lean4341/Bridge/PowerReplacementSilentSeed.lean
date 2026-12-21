import Bridge.PowerReplacementSilentDraw
import Bridge.PowerReplacementSilentAnchor
import Bridge.PowerReplacementSilentScale

/-!
# Data supplied by a single marked sample

An actual first-silent witness gives the conductor array and its
reference draw. No new global character is postulated.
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

structure Seed (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (odd : 3 ≤ p.val) {G : Type} [CommGroup G] [Fintype G] (hG : IsPGroup p.val G)
    (T : PrimeSet) (C : Subgroup G) (X : ℝ) where
  φ : ↥(MarkedSpace G X)
  silent : Box.Silent X (Tame.reduced T (Tame.markedCoordinates p odd hG φ)) (width E p) C

namespace Seed
variable [Fintype G] {odd : 3 ≤ p.val} {hG : IsPGroup p.val G} {T : PrimeSet}
  {C : Subgroup G} {X : ℝ} (r : Seed E p odd hG T C X)
  (ℓ : G →* Sampling.Cyclic p (d+1))
  (hb : ∀ q, bad E p q → q ∈ ({p} ∪ T : PrimeSet))
  (expected : ℕ → ℚ) {n : ℕ} (info : InertiaType ℓ C n d)

abbrev y := Tame.markedCoordinates p odd hG r.φ
abbrev t := Tame.reduced T r.y
abbrev count := Selection.size E ℓ T X r.t

abbrev data := Selection.bands E ℓ T X r.t r.silent hG hb expected
abbrev pivot := Selection.pivot E ℓ T X r.t r.silent hG hb expected info
abbrev draw := Selection.original E ℓ T X r.t r.silent hG hb expected info r.y odd

theorem counting : ((r.data ℓ hb expected).model r.y odd).A.Counting :=
  Selection.counting E ℓ T X r.t r.silent hG hb expected r.y odd

theorem first : (r.pivot ℓ hb expected info).First r.silent :=
  Selection.first E ℓ T X r.t r.silent hG hb expected info

theorem used :
    (r.pivot ℓ hb expected info).used r.y odd (r.draw ℓ hb expected info) ⊆
      PowerLocal.Split.support r.t :=
  Selection.present E ℓ T X r.t r.silent hG hb expected info r.y odd

theorem original :
    (r.pivot ℓ hb expected info).assembled r.y odd (r.draw ℓ hb expected info) = r.φ.val.val := by
  have eq := (Selection.reference E ℓ T X r.t r.silent hG hb expected info r.y odd
    (fun _ hq => (PowerLocal.Split.value_keep T r.y.2
      (fun ht => hq (Finset.mem_union_right _ ht))).symm)).original hG
  unfold y at eq
  rw [Tame.realize_marked] at eq
  exact eq

theorem keep : (r.pivot ℓ hb expected info).keep r.y odd X r.φ :=
  ⟨r.draw ℓ hb expected info,r.original ℓ hb expected info⟩

theorem anchored : (r.pivot ℓ hb expected info).Anchored r.y odd hG T X :=
  ⟨r.φ,r.keep ℓ hb expected info,r.silent,r.first ℓ hb expected info⟩

end Seed
end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.counting
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.keep
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.anchored
