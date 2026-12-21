import Bridge.PowerReplacementBatch

/-!
# The arithmetic draw associated to a batch of selected marks
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 120000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (d : ℕ)
local notation "M" => p.val ^ (d+1)
local notation "C" => Multiplicative (ZMod (M))
local notation "k" => ZMod p
variable (m : ℕ)

namespace Batch
variable {E p d m} (B : Batch E p d m)

def kept := B.base.kept ∪ Finset.univ.image B.place

theorem mem_kept (v : Nat.Primes) : v ∈ B.kept ↔ v ∈ B.base.kept ∨ v ∈ Set.range B.place := by
  simp only [kept,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range]

theorem covers (v : Nat.Primes) (h : v ∈ active E p B.seed ∨ bad E p v) : v ∈ B.kept := by
  rw [B.mem_kept]
  by_cases hv : v ∈ Set.range B.place
  · exact .inr hv
  · exact .inl (B.base.covers v (h.imp_left (B.active_off hv).mp))

def label (v : B.kept) : (C) :=
  if h : v.val ∈ Set.range B.place then (B.item h.choose).label
  else B.base.label ⟨v.val,((B.mem_kept v.val).mp v.property).resolve_right h⟩

def assignment : Assignment E p d where
  seed := B.seed
  lc := B.lc
  kept := B.kept
  covers := B.covers
  label := B.label

theorem label_at (i : Fin m) (h : B.place i ∈ B.assignment.kept) :
    B.assignment.label ⟨B.place i,h⟩ = (B.item i).label := by
  have hv : B.place i ∈ Set.range B.place := ⟨i,rfl⟩
  change B.label ⟨B.place i,h⟩ = _
  rw [label,dite_eq_left hv]
  exact congrArg (fun j => (B.item j).label) (B.separate hv.choose_spec)

theorem label_off {v : Nat.Primes} (hv : v ∈ B.base.kept) (h : v ∈ B.assignment.kept) :
    B.assignment.label ⟨v,h⟩ = B.base.label ⟨v,hv⟩ := by
  change B.label ⟨v,h⟩ = _
  rw [label,dite_eq_right (B.outside hv)]

theorem hit_at (i : Fin m) : B.assignment.hit (B.place i) := by
  rw [B.assignment.hit_iff (B.active_at i),B.label_at]
  change (B.item i).label ^ Nat.card (inertiaImage p d B.seed (B.place i)) = 1
  rw [transfer_image (B.inertia_at i)]
  exact (B.item i).effective

theorem hit_off {v : Nat.Primes} (hv : v ∉ Set.range B.place) :
    B.assignment.hit v ↔ B.base.hit v := by
  by_cases h : v ∈ active E p B.base.seed
  · rw [B.assignment.hit_iff ((B.active_off hv).mpr h),B.base.hit_iff h,
      B.label_off (B.base.covers v (.inl h))]
    change (B.base.label _) ^ Nat.card (inertiaImage p d B.seed v) = 1 ↔ _
    rw [transfer_image (B.inertia_off hv)]
  · exact iff_of_false
      (fun ha => h ((B.active_off hv).mp (B.assignment.active_of_hit ha)))
      (fun hb => h (B.base.active_of_hit hb))

def draw : Draw E p d m where
  A := B.assignment
  place := B.place
  injective := B.separate
  effective := B.hit_at
  wide i := (B.item i).wide

theorem future : B.draw.future 0 = Set.range B.place := by
  ext v
  simp only [Draw.future,draw,Set.mem_ofPred_eq,Nat.zero_le,true_and,Set.mem_range]

theorem seen : B.assignment.seen (B.draw.future 0) = B.base.seen ∅ := by
  rw [B.future]
  ext v
  constructor
  · intro h
    exact ⟨Set.notMem_empty _,h.2.imp_right (B.hit_off h.1).mp⟩
  · intro h
    have hv := B.outside (B.base.seen_kept ∅ h)
    exact ⟨hv,h.2.imp_right (B.hit_off hv).mpr⟩

theorem initial : B.draw.record 0 = B.base.table ∅ := by
  apply Assignment.table_of_match
  refine ⟨B.seen,?_,?_⟩
  · intro v hv
    exact B.inertia_off ((B.future ▸ hv.1))
  · intro v _ hv
    exact B.label_off (B.base.seen_kept ∅ hv) _

theorem total : B.draw.A.hits.card = m + B.base.hits.card := by
  rw [B.draw.total]
  apply congrArg (m+·)
  apply congrArg Finset.card
  ext v
  rw [B.draw.A.mem_outside,B.future,Assignment.hits,Finset.mem_filter]
  constructor
  · rintro ⟨hh,hv⟩
    have h := (B.hit_off hv).mp hh
    exact ⟨B.base.covers _ (.inl (B.base.active_of_hit h)),h⟩
  · rintro ⟨hb,hh⟩
    exact ⟨(B.hit_off (B.outside hb)).mpr hh,B.outside hb⟩

end Batch
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Batch.initial
#print axioms ECPoints.PowerLocal.Replacement.Batch.total
