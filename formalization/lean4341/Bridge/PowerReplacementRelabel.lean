import Bridge.PowerReplacementStrip

/-!
# Assigning arbitrary labels before deciding effectiveness

Keep the actual seed and directions of a batch, replacing all labels
at the selected positions by arbitrary values. The decision at i
uses only its own direction and label.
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

def rawLabel (v : B.kept) : Multiplicative (ZMod (p.val^(d+1))) :=
  if h : v.val ∈ Set.range B.place then z h.choose else B.label v

def relabel : Assignment E p d := {B.assignment with label := B.rawLabel z}

def wins (i : Fin m) : Prop :=
  z i ^ Nat.card (inertiaImage p d (B.item i).factor (B.place i)) = 1

theorem label_raw (i : Fin m) (h : B.place i ∈ (B.relabel z).kept) :
    (B.relabel z).label ⟨B.place i,h⟩ = z i := by
  have hi : B.place i ∈ Set.range B.place := ⟨i,rfl⟩
  change B.rawLabel z _ = _
  unfold rawLabel
  rw [dite_eq_left hi]
  exact congrArg z (B.separate hi.choose_spec)

theorem raw_iff (i : Fin m) :
    (B.relabel z).hit (B.place i) ↔ B.wins z i := by
  rw [(B.relabel z).hit_iff (B.active_at i),B.label_raw]
  change (z i) ^ Nat.card (inertiaImage p d B.seed (B.place i)) = 1 ↔ _
  rw [transfer_image (B.inertia_at i)]
  exact Iff.rfl

theorem raw_off {v : Nat.Primes} (hv : v ∉ Set.range B.place) :
    (B.relabel z).hit v ↔ B.base.hit v := by
  rw [← B.hit_off hv]
  constructor
  · rintro ⟨h,ha,hpow⟩
    exact ⟨h,ha,by simpa only [relabel,rawLabel,dite_eq_right hv,assignment] using hpow⟩
  · rintro ⟨h,ha,hpow⟩
    exact ⟨h,ha,by simpa only [relabel,rawLabel,dite_eq_right hv,assignment] using hpow⟩

theorem exposed_iff {v : Nat.Primes} (hv : v ∉ Set.range B.place) :
    v ∈ (B.relabel z).seen ∅ ↔ v ∈ B.base.seen ∅ := by
  simp only [Assignment.seen,Set.mem_ofPred_eq,B.raw_off z hv]

theorem table_off {v : Nat.Primes} (hv : v ∉ Set.range B.place) :
    (B.relabel z).table ∅ v = B.base.table ∅ v := by
  by_cases h : v ∈ (B.relabel z).seen ∅
  · have hs := (B.exposed_iff z hv).mp h
    rw [Assignment.table,Assignment.table,dite_eq_left h,dite_eq_left hs]
    apply congrArg some
    apply Prod.ext
    · exact MonoidHom.ext fun g => B.inertia_off hv g.val g.property
    · change B.rawLabel z _ = _
      unfold rawLabel
      rw [dite_eq_right hv]
      exact B.label_off (B.base.seen_kept ∅ hs) _
  · rw [Assignment.table,Assignment.table,dite_eq_right h,
      dite_eq_right (mt (B.exposed_iff z hv).mpr h)]

theorem given_off {v : Nat.Primes} (hv : v ∉ Set.range B.place) :
    B.assignment.table ∅ v = B.base.table ∅ v := by
  rw [← B.initial]
  change B.assignment.table ∅ v = B.assignment.table (B.draw.future 0) v
  rw [B.future]
  have h : v ∈ B.assignment.seen ∅ ↔ v ∈ B.assignment.seen (Set.range B.place) := by
    simp only [Assignment.seen,Set.mem_ofPred_eq,hv,Set.notMem_empty,not_false_eq_true]
  unfold Assignment.table
  by_cases e : v ∈ B.assignment.seen ∅
  · rw [dite_eq_left e,dite_eq_left (h.mp e)]
  · rw [dite_eq_right e,dite_eq_right (mt h.mpr e)]

theorem table_miss (i : Fin m) (h : ¬ B.wins z i) :
    (B.relabel z).table ∅ (B.place i) = none := by
  apply dite_eq_right
  intro hs
  exact h ((B.raw_iff z i).mp (hs.2.resolve_left (B.active_at i).1))

end Batch
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Batch.raw_iff
#print axioms ECPoints.PowerLocal.Replacement.Batch.table_off
#print axioms ECPoints.PowerLocal.Replacement.Batch.table_miss
