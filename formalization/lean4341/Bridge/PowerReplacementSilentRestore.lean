import Bridge.PowerReplacementSilentFirst
import Bridge.PowerReplacementSilentCell
import Bridge.HaarFiniteMarkedRedraw

/-!
# Restoring a genuine first-site redraw

Each eligible pair on the first-silent fibre restores precisely
the original marked character with its single pivot changed. This
identity applies on the global Galois group, before passing to any
projected labels or Frobenius choices.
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

theorem read_in_slots {q : Nat.Primes} (hq : q ∈ P.slots) :
    Tame.read (P.assembled y odd x) q =
      if q = x.2.1.val then x.2.2.val else 1 := by
  by_cases h : q = x.2.1.val
  · subst q
    rw [ite_eq_left rfl,P.silent_read]
  have miss : q ∉ Set.range ((J.model y odd).A.place (P.core y odd x)) := by
    rintro ⟨i,e⟩
    exact Finset.disjoint_left.mp (P.separate i) hq (e ▸ J.place_inside y odd _ i)
  rw [ite_eq_right h,Tame.read]
  exact (P.off y odd x miss h _ (Tame.lift_mem _)).trans
    (Removed.old_blank _ _ (fun e => P.good q hq (.inl e)) (P.inside hq) (Tame.lift_mem _))

omit [Fintype G] in
theorem pivot_away (u : P.Pair) {q : Nat.Primes} (hq : q ∉ P.slots)
    (g : GLoc q) (hg : g ∈ inertia q) : P.pivot u (North.loc q g) = 1 :=
  Orientation.conductor.away _ _ (P.divides u) q
    (fun eq => hq (eq.symm ▸ (Finset.mem_filter.mp u.1.property).1)) g hg

theorem switch_away (u : P.Pair) {q : Nat.Primes} (hq : q ∉ P.slots)
    (g : GLoc q) (hg : g ∈ inertia q) :
    P.assembled y odd (x.1,u) (North.loc q g) = P.assembled y odd x (North.loc q g) := by
  unfold assembled
  rw [MonoidHom.mul_apply,MonoidHom.mul_apply,
    P.pivot_away _ hq g hg,P.pivot_away _ hq g hg]
  rfl

namespace First
variable {P y odd hG T φ A} (hf : P.First A)
  (eq : φ.val.val = P.assembled y odd x)

include eq in
theorem read_after (v : A.Fiber) {q : Nat.Primes} (ne : q ≠ p) :
    Tame.read (Tame.markFiber p T odd hG φ A v).val.val q =
      Tame.read (P.assembled y odd (x.1,hf.draw v)) q := by
  by_cases hu : q ∈ ({p} ∪ T : PrimeSet)
  · have ht : q ∈ T := (Finset.mem_union.mp hu).resolve_left (mt Finset.mem_singleton.mp ne)
    have hs : q ∉ P.slots := fun hs => ((hf q).mp hs).2 hu
    have he := Tame.redrawn_excluded T (Tame.markedCoordinates p odd hG φ) v.val ht ne
    rw [Tame.realize_marked] at he
    refine he.trans ?_
    change Tame.read φ.val.val q = _
    rw [eq,Tame.read,Tame.read]
    exact (P.switch_away y odd x _ hs _ (Tame.lift_mem q)).symm
  rw [(Tame.markFiber_reads p T odd hG φ A v).value _ hu]
  by_cases hq : q ∈ P.slots
  · rw [hf.value v hq,P.read_in_slots y odd _ hq]
  rw [hf.elsewhere v hq,← (Box.reads_marked p T odd hG φ).value _ hu,eq,Tame.read,Tame.read]
  exact (P.switch_away y odd x _ hq _ (Tame.lift_mem q)).symm


include eq in
theorem restore (v : A.Fiber) :
    (Tame.markFiber p T odd hG φ A v).val.val =
      P.assembled y odd (x.1,hf.draw v) := by
  let r := Tame.markFiber_reads p T odd hG φ A v
  refine Patching.determined _ _ r.lc (P.assembled_lc y odd _) ?_
  intro q g hg
  by_cases hp : q = p
  · subst q
    have hs : p ∉ P.slots := fun hs => P.good p hs (.inl rfl)
    have he := Tame.redrawn_wild T (Tame.markedCoordinates p odd hG φ) v.val g hg
    rw [Tame.realize_marked] at he
    refine he.trans ?_
    change φ.val.val (North.loc p g) = _
    rw [eq]
    exact (P.switch_away y odd x _ hs g hg).symm
  exact Tame.same_on_inertia p q hp hG r.lc (P.assembled_lc y odd _)
    (hf.read_after x eq v hp) g hg

end First

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.First.restore
