import Bridge.PowerReplacement
import Bridge.PowerDecisions
import Bridge.PowerInitial
import Bridge.PowerStagePairing

/-!
# Assigned-label Selmer spaces

The assigned character at a retained prime uses just the inertia of
the seed and the prescribed label. At any stage, the only sites read
are the unmasked bad and effective primes. Arbitrary labels have an
actual global realization, and one realization works for every stage.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 330000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 93000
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

/-- All prime choices and assigned final labels for a single outcome. -/
structure Assignment where
  seed : North.GQ →* (C)
  lc : IsLocallyConstant seed
  kept : Finset Nat.Primes
  covers : ∀ v, v ∈ active E p seed ∨ bad E p v → v ∈ kept
  label : kept → (C)

namespace Assignment
variable {E p d} (A : Assignment E p d) (odd : 3 ≤ p.val)
  (hi : (residual E p).IsIrreducible) (T : Set Nat.Primes)

def hit (v : Nat.Primes) : Prop :=
  ∃ h : v ∈ A.kept, v ∈ active E p A.seed ∧
    (A.label ⟨v,h⟩) ^ Nat.card (inertiaImage p d A.seed v) = 1

theorem active_of_hit {v} (h : A.hit v) : v ∈ active E p A.seed := h.choose_spec.1

theorem hit_iff {v} (hv : v ∈ active E p A.seed) :
    A.hit v ↔ (A.label ⟨v,A.covers v (.inl hv)⟩) ^ Nat.card (inertiaImage p d A.seed v) = 1 :=
  ⟨fun h => h.choose_spec.2,fun e => ⟨_,hv,e⟩⟩

theorem hit_iff_dvd {v} (hv : v ∈ active E p A.seed)
    {j : ℕ} (card : Nat.card (inertiaImage p d A.seed v) = p.val ^ j) :
    A.hit v ↔ p.val ^ (d+1-j) ∣ (A.label ⟨v,A.covers v (.inl hv)⟩).toAdd.val := by
  have h := Nat.card_le_card_of_injective _ (inertiaImage p d A.seed v).subtype_injective
  rw [card,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod] at h
  rw [A.hit_iff hv,card,power_value p d ((Nat.pow_le_pow_iff_right p.property.one_lt).mp h)]

def seen : Set Nat.Primes := {v | v ∉ T ∧ (bad E p v ∨ A.hit v)}

theorem seen_kept {v : Nat.Primes} (hv : v ∈ A.seen T) : v ∈ A.kept :=
  A.covers _ (hv.2.elim Or.inr (fun h => Or.inl (A.active_of_hit h)))

/-- Local data that are actually read before the next step. -/
def visible (v : Nat.Primes) (hv : v ∈ A.seen T) : GLoc v →* (C) :=
  withLabel v (A.label ⟨v,A.seen_kept T hv⟩) A.seed

def condition (v : Nat.Primes) : Submodule (k) (classesAt E p v) :=
  if hv : v ∈ A.seen T then Higher.space E p d v (localDecoded p v d (A.visible T v hv))
  else unramifiedAt E p v

def space := withConditions E p (A.condition T)

variable {q : Nat.Primes} {β : North.GQ →* Multiplicative (ZMod (p.val^(d+1)))}
  (R : Realized E p d A.kept A.label A.seed q β)

include odd R in
theorem effective_iff_hit (v : Nat.Primes) :
    v ∈ retainedEffective E p d β ↔ A.hit v := by
  by_cases hv : v ∈ active E p A.seed
  · obtain ⟨D⟩ := exists_presentation E p d A.seed odd A.lc
    obtain ⟨j,_,hj,card⟩ := D.active_order v hv
    have act : v ∈ active E p β := by rw [R.active_eq]; exact hv
    have hmem := A.covers v (.inl hv)
    have ne : v ≠ q := fun h => R.auxiliary.fresh (h ▸ hmem)
    have hc := R.inertia_image ne
    have hcard : Nat.card (inertiaImage p d β v) = p.val ^ j := by rw [hc,card]
    let K := Coef.standard p.val d
    have hh : (M) = p.val ^ (d+1-j) * p.val ^ j := by rw [← pow_add,Nat.sub_add_cancel hj]
    rw [effective_iff E p v d K β R.lc odd act hcard _ (froben_frob _),
      A.hit_iff_dvd hv card,effective,order_test K.C hh (pow_pos p.property.pos _) K.primitive]
    have he : β (North.loc v (North.frob v)) = A.label ⟨v,hmem⟩ := R.frob_value ⟨v,hmem⟩
    rw [he]
  · exact iff_of_false (fun h => hv (R.active_eq ▸ h.1)) (fun h => hv (A.active_of_hit h))

include odd R in
theorem condition_eq (v : Nat.Primes) : A.condition T v = stageAt E p d β T v := by
  unfold condition
  split
  · next hv =>
      rw [stageAt,ite_eq_right hv.1]
      have he : β.comp (North.loc v) = A.visible T v hv := R.local_eq ⟨v,A.seen_kept T hv⟩
      rw [← he]
      rfl
  · next hv =>
      by_cases ht : v ∈ T
      · rw [stageAt,ite_eq_left ht]
      · exact (stage_inactive E p v d β R.lc odd T (fun hb => hv ⟨ht,.inl hb⟩)
          (fun h => hv ⟨ht,.inr ((A.effective_iff_hit odd R v).mp h.1)⟩)).symm

include odd R in
theorem space_eq : A.space T = stage E p d β T :=
  congrArg (withConditions E p) (funext fun v => A.condition_eq odd T R v)

include odd R in
theorem final_eq : A.space ∅ = Higher.tupleSel E p d (decoded p d β) :=
  (A.space_eq odd ∅ R).trans (stage_end E p d β)

include odd hi in
theorem exists_realization :
    ∃ (v : Nat.Primes) (γ : North.GQ →* (C)), Realized E p d A.kept A.label A.seed v γ :=
  (frequently_realized E p d odd hi A.kept A.label A.seed A.lc).exists

include odd hi in
theorem perp (hp : p ∉ T) (v : Nat.Primes) : SelfPerp E p v (A.condition T v) := by
  obtain ⟨_,γ,R₀⟩ := A.exists_realization odd hi
  rw [A.condition_eq odd T R₀ v]
  exact stage_perp E p v d γ R₀.lc odd T hp

include odd hi in
theorem finite : Finite (A.space T) := by
  obtain ⟨_,γ,R₀⟩ := A.exists_realization odd hi
  rw [A.space_eq odd T R₀]
  exact stage_finite E p d γ R₀.lc odd T

end Assignment
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Assignment.effective_iff_hit
#print axioms ECPoints.PowerLocal.Replacement.Assignment.space_eq
#print axioms ECPoints.PowerLocal.Replacement.Assignment.final_eq
#print axioms ECPoints.PowerLocal.Replacement.Assignment.perp
