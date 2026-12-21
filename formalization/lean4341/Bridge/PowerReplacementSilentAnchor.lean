import Bridge.PowerReplacementSilentRestore

/-!
# The first silent interval is constant throughout the stratum

Only width-two sites and the silent interval are changed. The
presence of an earlier width-zero prime of the prescribed type is
therefore unchanged. A witness need only be supplied once.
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
  (hG : IsPGroup p.val G) (T : PrimeSet) (φ : ↥(MarkedSpace G X))
  (A : Box.Silent X (Tame.reduced T (Tame.markedCoordinates p odd hG φ)) (width E p) P.sub)

def Anchored (X : ℝ) : Prop :=
  ∃ φ : ↥(MarkedSpace G X), P.keep y odd X φ ∧
    ∃ A : Box.Silent X (Tame.reduced T (Tame.markedCoordinates p odd hG φ)) (width E p) P.sub,
      P.First A

theorem away_zero {q : Nat.Primes} (hq : q ∉ P.slots) (hw : width E p q = 0) :
    Tame.read (P.assembled y odd x) q = Tame.read (Removed.old J.T y) q := by
  have miss : q ∉ Set.range ((J.model y odd).A.place (P.core y odd x)) := by
    rintro ⟨i,rfl⟩
    exact (by decide : (2:ℕ) ≠ 0) ((J.place_wide y odd (P.core y odd x) i).symm.trans hw)
  have ne : q ≠ x.2.1.val := fun he => hq (he.symm ▸ (Finset.mem_filter.mp x.2.1.property).1)
  exact P.off y odd x miss ne _ (Tame.lift_mem q)

namespace First
variable {P y odd hG T φ A} (hf : P.First A)
  {ψ : ↥(MarkedSpace G X)}
  (B : Box.Silent X (Tame.reduced T (Tame.markedCoordinates p odd hG ψ)) (width E p) P.sub)
  {x} {z : P.Draw y odd}
  (eq : φ.val.val = P.assembled y odd x) (ez : ψ.val.val = P.assembled y odd z)

include hf ez in
theorem upper : B.first.val ≤ A.first.val := by
  have hu := hf.slot z.2
  have he := (Box.reads_marked p T odd hG ψ).value _ hu.2
  rw [ez,P.silent_read] at he
  have hs := (PowerLocal.Split.value_ne_one_iff _ _).mp
    (he.symm ▸ P.pivot_nontrivial z.2 : PowerLocal.Split.value
      (Tame.reduced T (Tame.markedCoordinates p odd hG ψ)) z.2.1.val ≠ 1)
  apply B.first_le
  exact (Box.mem_silentSites _ _ _ _).mpr
    ⟨Box.occupied_subset _ _ A.first.property,_,hs,hu.1,P.width_zero z.2,
      (congrArg Subgroup.zpowers he.symm).trans z.2.2.property⟩

include hf eq ez in
theorem lower : A.first.val ≤ B.first.val := by
  obtain ⟨hi,q,hq,hr,hw,hc⟩ := (Box.mem_silentSites _ _ _ _).mp B.first_mem
  by_cases hs : q ∈ P.slots
  · exact (Box.interval_unique A.large (Box.occupied_subset _ _ A.first.property)
      hi ((hf q).mp hs).1 hr).le
  have hu := PowerLocal.Split.outside _ hq
  have e : PowerLocal.Split.value (Tame.reduced T (Tame.markedCoordinates p odd hG φ)) q =
      PowerLocal.Split.value (Tame.reduced T (Tame.markedCoordinates p odd hG ψ)) q := by
    rw [← (Box.reads_marked p T odd hG φ).value q hu,← (Box.reads_marked p T odd hG ψ).value q hu,
      eq,ez,P.away_zero y odd x hs hw,P.away_zero y odd z hs hw]
  have hq' := (PowerLocal.Split.value_ne_one_iff _ _).mp
    (e ▸ (PowerLocal.Split.value_ne_one_iff _ _).mpr hq :
      PowerLocal.Split.value (Tame.reduced T (Tame.markedCoordinates p odd hG φ)) q ≠ 1)
  exact A.first_le ((Box.mem_silentSites _ _ _ _).mpr
    ⟨hi,q,hq',hr,hw,(congrArg Subgroup.zpowers e).trans hc⟩)

include hf eq ez in
theorem stable : P.First B := by
  intro q
  rw [le_antisymm (hf.upper B ez) (hf.lower B eq ez)]
  exact hf q

end First


theorem anchored_first (ha : P.Anchored y odd hG T X) (hk : P.keep y odd X φ) :
    P.First A := by
  obtain ⟨ψ,⟨z,hz⟩,B,hB⟩ := ha
  obtain ⟨x,hx⟩ := hk
  exact hB.stable A hz.symm hx.symm

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.First.stable
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.anchored_first
