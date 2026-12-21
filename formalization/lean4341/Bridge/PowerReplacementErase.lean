import Bridge.PowerReplacementRelabel

/-!
# Deleting all ineffective factors from an assigned-label sample

The remaining seed may have different unramified Frobenius values
at every retained place. The table still agrees because those places
use their assigned labels. This is a statement about the replacement
experiment, with no claim about deleting factors before resampling.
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
namespace Batch
variable (B : Batch E p d m)
variable (z : Fin m → Multiplicative (ZMod (p.val^(d+1))))

theorem chosen_inertia (i : Fin m) {q : Nat.Primes} (eq : q = B.place i)
    (g : GLoc q) (hg : g ∈ inertia q) :
    B.seed (North.loc q g) = (B.item i).factor (North.loc q g) := by
  subst q
  exact B.inertia_at i g hg

theorem chosen_label (i : Fin m) {q : Nat.Primes} (eq : q = B.place i)
    (h : q ∈ B.assignment.kept) :
    B.assignment.label ⟨q,h⟩ = (B.item i).label := by
  subst q
  exact B.label_at i h

variable {r : ℕ} (D : Batch E p d r) (e : Fin r → Fin m)

structure Retains : Prop where
  base : D.base = B.base
  slots : ∀ i, B.wins z i ↔ i ∈ Set.range e
  places : ∀ j, D.place j = B.place (e j)
  factors : ∀ j, (D.item j).factor = (B.item (e j)).factor
  labels : ∀ j, (D.item j).label = z (e j)

namespace Retains
variable {B z D e} (h : B.Retains z D e)
include h

theorem entry_eq (j : Fin r) :
    (B.relabel z).table ∅ (B.place (e j)) = D.assignment.table ∅ (B.place (e j)) := by
  have hs : B.place (e j) ∈ (B.relabel z).seen ∅ :=
    ⟨Set.notMem_empty _,.inr ((B.raw_iff z _).mpr ((h.slots _).mpr ⟨j,rfl⟩))⟩
  have ht : B.place (e j) ∈ D.assignment.seen ∅ := by
    rw [← h.places]
    exact ⟨Set.notMem_empty _,.inr (D.hit_at j)⟩
  rw [Assignment.table,Assignment.table,dite_eq_left hs,dite_eq_left ht]
  apply congrArg some
  apply Prod.ext
  · apply MonoidHom.ext
    intro g
    have ht' := D.chosen_inertia j (h.places j).symm g.val g.property
    rw [h.factors] at ht'
    exact (B.inertia_at (e j) g.val g.property).trans ht'.symm
  · exact (B.label_raw z (e j) _).trans ((h.labels j).symm.trans
      (D.chosen_label j (h.places j).symm _).symm)

theorem table : (B.relabel z).table ∅ = D.assignment.table ∅ := by
  funext q
  by_cases hq : q ∈ Set.range B.place
  · obtain ⟨i,rfl⟩ := hq
    by_cases ok : B.wins z i
    · obtain ⟨j,rfl⟩ := (h.slots i).mp ok
      exact h.entry_eq j
    have miss : B.place i ∉ Set.range D.place := by
      rintro ⟨j,hj⟩
      exact ok ((h.slots i).mpr ⟨j,B.separate ((h.places j).symm.trans hj)⟩)
    have outside : B.place i ∉ B.base.seen ∅ :=
      fun hb => B.fresh i (B.base.seen_kept ∅ hb)
    rw [B.table_miss z i ok,D.given_off miss,h.base,Assignment.table,dite_eq_right outside]
  · have miss : q ∉ Set.range D.place := by
      rintro ⟨j,hj⟩
      exact hq ⟨e j,(h.places j).symm.trans hj⟩
    rw [B.table_off z hq,D.given_off miss,h.base]

theorem matchData : (B.relabel z).Match ∅ D.assignment ∅ :=
  Assignment.match_of_table _ _ _ _ h.table

theorem space : (B.relabel z).space ∅ = D.assignment.space ∅ :=
  Assignment.same_space _ _ _ _ h.matchData

theorem total : (B.relabel z).hits.card = r + B.base.hits.card := by
  have hv := Assignment.same_view _ _ _ _ h.matchData
  have he := (B.relabel z).outside_eq ∅ (A' := D.assignment) (T' := ∅) hv
  have eq : (B.relabel z).hits = D.assignment.hits := by
    simpa only [Assignment.outside,Set.notMem_empty,not_false_eq_true,and_true,Assignment.hits]
      using he
  rw [eq,← h.base]
  exact D.total

end Retains
end Batch
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Batch.Retains.table
#print axioms ECPoints.PowerLocal.Replacement.Batch.Retains.space
#print axioms ECPoints.PowerLocal.Replacement.Batch.Retains.total
