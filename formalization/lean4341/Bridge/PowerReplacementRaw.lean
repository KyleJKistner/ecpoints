import Bridge.PowerReplacementErase
import Bridge.PowerReplacementCyclic

/-!
# Cyclic rows before the effectiveness test

A position contains a split prime, a generator of the prescribed
inertia subgroup, and an unrestricted label. The assignment is
formed before discarding any factors. The comparison of spaces
uses equality of visible tables, including the labels at the base.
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
open Positions

namespace Panel
variable (B : Panel E p d) (D : Orientation)

abbrev Raw := ↥(B.band.eligible B.K) × Choice.Direction p d B.n × Sampling.Cyclic p (d+1)

def succeeds (x : B.Raw) : Prop := Sampling.Effective p (d+1) (B.n+1) x.2.2

abbrev Negative := {x : B.Raw // ¬B.succeeds x}

def dummy (x : B.Raw) : B.X := (x.1,x.2.1,⟨1,by simp [Sampling.Effective]⟩)

def pack (x : B.Raw) (h : B.succeeds x) : B.X := (x.1,x.2.1,⟨x.2.2,h⟩)

def forget (x : B.X) : B.Raw := (x.1,x.2.1,x.2.2.val)

theorem pack_forget (x : B.X) : B.pack (B.forget x) x.2.2.property = x := rfl
theorem forget_pack (x : B.Raw) (h : B.succeeds x) : B.forget (B.pack x h) = x := rfl

theorem forget_inj : Function.Injective B.forget := by
  intro x y e
  exact Prod.ext (congrArg (fun z : B.Raw => z.1) e) (Prod.ext (congrArg (fun z : B.Raw => z.2.1) e)
    (Subtype.ext (congrArg (fun z : B.Raw => z.2.2) e)))

theorem inertia_order (x : B.X) :
    Nat.card (inertiaImage p d (B.mark D x).factor (B.q x)) = p.val^(B.n+1) := by
  have ok : orderOf x.2.1.val ∣ (B.q x).val-1 := by rw [x.2.1.property]; exact (B.spec x).2
  have e : inertiaImage p d (B.mark D x).factor (B.q x) = Subgroup.zpowers x.2.1.val :=
    D.inertia (B.q x) x.2.1.val ok
  rw [e,Nat.card_zpowers,x.2.1.property]

end Panel

namespace ArrayData
variable (A : ArrayData E p d m) (D : Orientation)

abbrev Raw := ∀ i, (A.panel i).Raw

def fullBatch (x : A.Raw) : Batch E p d m :=
  (A.strip D).batch (fun i => (A.panel i).dummy (x i))

def labels (x : A.Raw) (i : Fin m) := (x i).2.2

def assigned (x : A.Raw) := (A.fullBatch D x).relabel (A.labels x)

def mask (x : A.Raw) : Finset (Fin m) :=
  Finset.univ.filter (fun i => (A.panel i).succeeds (x i))

theorem mem_mask (x : A.Raw) (i : Fin m) :
    i ∈ A.mask x ↔ (A.panel i).succeeds (x i) := by simp [mask]

theorem wins_iff (x : A.Raw) (i : Fin m) :
    (A.fullBatch D x).wins (A.labels x) i ↔ i ∈ A.mask x := by
  let y := (A.panel i).dummy (x i)
  rw [A.mem_mask]
  change (x i).2.2 ^ Nat.card (inertiaImage p d ((A.panel i).mark D y).factor
    ((A.panel i).q y)) = 1 ↔ _
  rw [(A.panel i).inertia_order D y]
  exact power_value p d (Nat.succ_le_succ (A.panel i).le) _

theorem hits_iff (x : A.Raw) (i : Fin m) :
    (A.assigned D x).hit (x i).1.val ↔ i ∈ A.mask x :=
  ((A.fullBatch D x).raw_iff (A.labels x) i).trans (A.wins_iff D x i)

def positions (s : Finset (Fin m)) : Fin s.card ≃ ↥s := (s.orderIsoOfFin rfl).toEquiv

def atIndex (s : Finset (Fin m)) (j : Fin s.card) := (positions s j).val

theorem atIndex_mono (s : Finset (Fin m)) : StrictMono (atIndex s) :=
  fun _ _ e => (s.orderIsoOfFin rfl).strictMono e

theorem index_range (s : Finset (Fin m)) (i : Fin m) :
    i ∈ Set.range (atIndex s) ↔ i ∈ s := by
  constructor
  · rintro ⟨j,rfl⟩
    exact (positions s j).property
  · intro h
    exact ⟨(positions s).symm ⟨i,h⟩,congrArg Subtype.val ((positions s).apply_symm_apply ⟨i,h⟩)⟩

def pick (s : Finset (Fin m)) : ArrayData E p d s.card where
  base := A.base
  panel j := A.panel (atIndex s j)
  disjoint i j ne := A.disjoint (atIndex s i) (atIndex s j) ((atIndex_mono s).injective.ne ne)
  fresh j := A.fresh (atIndex s j)

abbrev On (s : Finset (Fin m)) := {x : A.Raw // A.mask x = s}

def chosen (s : Finset (Fin m)) (x : A.On s) : Row (A.pick s).X := fun j =>
  (A.panel (atIndex s j)).pack (x.val _) ((A.mem_mask _ _).mp (by
    rw [x.property]
    exact (positions s j).property))

theorem retains (s : Finset (Fin m)) (x : A.On s) :
    (A.fullBatch D x.val).Retains (A.labels x.val)
      (((A.pick s).strip D).batch (A.chosen s x)) (atIndex s) :=
  ⟨rfl,fun i => by rw [A.wins_iff,x.property,index_range],fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem assigned_space (s : Finset (Fin m)) (x : A.On s) :
    (A.assigned D x.val).space ∅ =
    (((A.pick s).strip D).batch (A.chosen s x)).assignment.space ∅ :=
  (A.retains D s x).space

def rawRank (x : A.Raw) := finrank (ZMod p) ((A.assigned D x).space ∅)

theorem rank_on (s : Finset (Fin m)) (x : A.On s) :
    A.rawRank D x.val = (A.pick s).rank D (A.chosen s x) := by
  unfold rawRank rank
  rw [A.assigned_space D s x]

theorem raw_total (x : A.Raw) :
    (A.assigned D x).hits.card = (A.mask x).card + A.base.hits.card :=
  (A.retains D (A.mask x) ⟨x,rfl⟩).total

end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.hits_iff
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.assigned_space
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.rank_on
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.raw_total
