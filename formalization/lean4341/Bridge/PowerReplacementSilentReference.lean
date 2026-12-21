import Bridge.PowerReplacementSilentUsed

/-!
# Recovering the reference character

The old character is obtained by deleting all variable intervals.
One occupied prime per interval with its original inertia generator
suffices to put the whole character back, including wild inertia.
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
variable {X : ℝ}

variable (x : P.Draw y odd)
local notation "A₀" => RankStratum.A (J.model y odd)
local notation "v₀" => ArrayData.place (A₀) (P.core y odd x)
local notation "q₀" => Subtype.val (Prod.fst (Prod.snd x))

structure Reference : Prop where
  covered : ∀ q ∈ J.T, q ∈ PowerLocal.Split.support y.2 → q ∈ P.used y odd x
  slots : ∀ i : Fin m, PowerLocal.Split.value y.2 ((v₀) i) = (x.1.2 i).val
  silent : PowerLocal.Split.value y.2 (q₀) = x.2.2.val

namespace Reference

variable {P y odd x} (r : P.Reference y odd x)

include r in
theorem read {q : Nat.Primes} (hp : q ≠ p) :
    Tame.read (P.assembled y odd x) q = Tame.read (Tame.realize y).val q := by
  rw [Tame.read_value y hp]
  by_cases hq : q ∈ P.used y odd x
  · rcases (P.mem_used y odd x q).mp hq with rfl | ⟨i,rfl⟩
    · exact (P.silent_read y odd x).trans r.silent.symm
    · exact (P.slot_read y odd x i).trans (r.slots i).symm
  have he := not_or.mp (mt (P.mem_used y odd x q).mpr hq)
  have hh : Tame.read (P.assembled y odd x) q = Tame.read (Removed.old J.T y) q :=
    P.off y odd x he.2 he.1 _ (Tame.lift_mem q)
  by_cases ht : q ∈ J.T
  · rw [hh,PowerLocal.Split.value_off _ (fun h => hq (r.covered q ht h))]
    exact Removed.old_blank _ _ hp ht (Tame.lift_mem q)
  exact hh.trans (Removed.old_read _ _ hp ht)

include r in
theorem original (hG : IsPGroup p.val G) :
    P.assembled y odd x = (Tame.realize y).val := by
  refine Patching.determined _ _ (P.assembled_lc y odd x) (Tame.realize y).property.1 ?_
  intro q g hg
  by_cases hp : q = p
  · subst q
    have miss : p ∉ Set.range (v₀) := by
      rintro ⟨i,e⟩
      exact P.place_ne y odd x i e
    exact (P.off y odd x miss (P.pivot_ne y odd x).symm g hg).trans
      ((Removed.old_wild J.T y g hg).trans (Tame.combine_wild y.1 y.2 g hg).symm)
  exact Tame.same_on_inertia p q hp hG (P.assembled_lc y odd x)
    (Tame.realize y).property.1 (r.read hp) g hg

end Reference

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Reference.original
