import Bridge.PowerReplacementConductorRecord

/-!
# Direct checks for a conductor row

It suffices to keep the full wild restriction and off-band tame
values fixed, permit arbitrary quiet primes in the deleted part,
and record the visible projected marks and final Frobenius values.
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
variable (J : ConductorBands E m ℓ) [Fintype G] {a : ℕ} {Y : ℝ}
  (y : Tame.Coordinates p a G Y) (odd : 3 ≤ p.val)
  (hG : IsPGroup p.val G) {X : ℝ} (c : (J.model y odd).A.Core)
  (z : (J.model y odd).A.Values (J.model y odd).I c) (φ : ↥(MarkedSpace G X))

theorem read_marked {q : Nat.Primes} (hq : q ≠ p) :
    PowerLocal.Split.value (Tame.markedCoordinates p odd hG φ).2 q = Tame.read φ.val.val q := by
  rw [← Tame.read_value _ hq,Tame.realize_marked]
  rfl

theorem wild_marked (g : GLoc p) (hg : g ∈ inertia p) :
    Tame.wild (Tame.markedCoordinates p odd hG φ).1 (North.loc p g) =
      φ.val.val (North.loc p g) := by
  let u := Tame.markedCoordinates p odd hG φ
  have e : (Tame.realize u).val (North.loc p g) = Tame.wild u.1 (North.loc p g) :=
    Tame.combine_wild u.1 u.2 g hg
  rw [Tame.realize_marked] at e
  exact e.symm

theorem absent_p (x : Tame.Coordinates p a G Y) : PowerLocal.Split.value x.2 p = 1 :=
  PowerLocal.Split.value_off x.2 (fun hs => Tame.prime_out x.2
    ((PowerLocal.Split.mem_support x.2 p).mp hs))

structure Direct : Prop where
  kind : J.Kind y odd c φ
  wild : ∀ g ∈ inertia p, Tame.wild y.1 (North.loc p g) = φ.val.val (North.loc p g)
  old : ∀ q ∉ J.T, q ≠ p → PowerLocal.Split.value y.2 q = Tame.read φ.val.val q
  deleted : ∀ q ∈ J.T, q ∉ Set.range ((J.model y odd).A.place c) → q ≠ p →
    bad E p q ∨ 0 < width E p q → ℓ (Tame.read φ.val.val q) = 1
  directions : ∀ i, ℓ (Tame.read φ.val.val ((J.model y odd).A.place c i)) = (c.2 i).val
  values : ∀ q : ↥((J.model y odd).A.sites (J.model y odd).I c),
    ℓ (φ.val.val (Frob q.val)) = z q

theorem Direct.observed {J : ConductorBands E m ℓ} {y : Tame.Coordinates p a G Y}
    {odd : 3 ≤ p.val} {c : (J.model y odd).A.Core}
    {z : (J.model y odd).A.Values (J.model y odd).I c} {φ : ↥(MarkedSpace G X)}
    (h : J.Direct y odd c z φ) (hG : IsPGroup p.val G) : J.Observed y odd hG c z φ := by
  let u := Tame.markedCoordinates p odd hG φ
  have hw (g : GLoc p) (hg : g ∈ inertia p) :
      Tame.wild y.1 (North.loc p g) = Tame.wild u.1 (North.loc p g) :=
    (h.wild g hg).trans (wild_marked odd hG φ g hg).symm
  have ht (q : Nat.Primes) (hq : q ∉ J.T) :
      PowerLocal.Split.value y.2 q = PowerLocal.Split.value u.2 q := by
    by_cases e : q = p
    · subst q
      exact (absent_p y).trans (absent_p u).symm
    · exact (h.old q hq e).trans (read_marked odd hG φ e).symm
  refine ⟨h.kind,Removed.baseline_eq ℓ J.T y u (fun g hg => congrArg ℓ (hw g hg))
    (fun q hq _ => congrArg ℓ (ht q hq)),Removed.divisor_eq J.T y u
      (fun g hg => by rw [hw g hg]) (fun q hq => by rw [ht q hq]),?_,h.directions,h.values⟩
  intro q hq hn ne test
  rw [read_marked odd hG φ ne]
  exact h.deleted q hq hn ne test

end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.read_marked
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.wild_marked
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.Direct.observed
