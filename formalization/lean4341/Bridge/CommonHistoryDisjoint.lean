import Bridge.CommonHistoryMarkAux

/-!
# Compatibility of the base exclusions and frozen nonquiet labels
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.Marking
open Finset
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic hiding Frob


open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record

open ECPoints.Global.NorthBridge (Frob)
open ECPoints.PowerLocal.Replacement
open ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Curve
open ECPoints.PowerLocal.Box
open scoped Topology

open ECPoints.PowerLocal ECPoints.Conductor
open ECPoints.Global.NorthBridge (Frob)
open ECPoints.Global.NorthBridge
open FrobeniusAverage

variable {G : Type} [CommGroup G] [Fintype G] {C : Subgroup G}
    {p : Nat.Primes} {k n : ℕ} {ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))}
    (T : InertiaType ℓ C n k) (hk : k ≤ n)
    {q : Nat.Primes} (div : p.val ^ (n+1) ∣ q.val - 1)

local notation "N" => p.val ^ (n+1)
local notation "M" => p.val ^ (k+1)

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (B base : Finset Nat.Primes) (z : B → Multiplicative (ZMod (p.val ^ (k+1))))
    (x y : ℝ)

theorem enlarge (i : Nat.Primes) (t : G)
    (h : (i,t) ∈ slot E p k ℓ C B z base x y) (hoff : i ∉ B) :
    (i,t) ∈ slot E p k ℓ C B z (base ∪ B) x y := by
  rw [mem_slot] at h ⊢
  obtain ⟨hw,ht⟩ := h
  obtain ⟨hr,hb⟩ := mem_sdiff.mp hw
  exact ⟨mem_sdiff.mpr ⟨hr,fun m => (mem_union.mp m).elim hb hoff⟩,ht⟩

theorem disjoint_slot
    (off : ∀ i ∈ B, i ∈ base ∨ MarkedData.width E p i ≠ 0 ∨ i ∉ window x y base) :
    slot E p k ℓ C B z (base ∪ B) x y = slot E p k ℓ C B z base x y := by
  ext ⟨i,t⟩
  constructor
  · intro h
    rw [mem_slot] at h ⊢
    obtain ⟨hw,ht⟩ := h
    obtain ⟨hr,hb⟩ := mem_sdiff.mp hw
    exact ⟨mem_sdiff.mpr ⟨hr,fun m => hb (mem_union_left _ m)⟩,ht⟩
  · intro h
    obtain ⟨hw,_,_,h0,_⟩ := (mem_slot E B base z x y i t).mp h
    exact enlarge E B base z x y i t h (fun j => (off i j).elim (mem_sdiff.mp hw).2
      (fun e => e.elim (fun hn => hn h0) (fun hn => hn hw)))

variable {a : G} (hs : ∀ i, ECPoints.Statement.IsBadPrime E p i → i ∈ base)

include T hk hs in
theorem aux_of_fresh (h : (q,a) ∈ slot E p k ℓ C B z base x y)
    (fresh : q ∉ B) (hd : orderOf a ∣ q.val-1) :
    Auxiliary E p k B z q (ℓ.comp (Orientation.conductor.factor q a hd)) :=
  actual_aux T hk E B (base ∪ B) z x y
    (fun i hi => mem_union_left _ (hs i hi)) Finset.subset_union_right
    (enlarge E B base z x y q a h fresh) hd

include T hk hs in
theorem aux_of_active (h : (q,a) ∈ slot E p k ℓ C B z base x y)
    (off : ∀ i ∈ B, i ∈ base ∨ MarkedData.width E p i ≠ 0)
    (hd : orderOf a ∣ q.val-1) :
    Auxiliary E p k B z q (ℓ.comp (Orientation.conductor.factor q a hd)) := by
  obtain ⟨hw,_,_,h0,_⟩ := (mem_slot E B base z x y q a).mp h
  exact aux_of_fresh T hk E B base z x y hs h
    (fun j => (off q j).elim (mem_sdiff.mp hw).2 (fun hn => hn h0)) hd

#print axioms aux_of_active
#print axioms disjoint_slot

end ECPoints.Conductor.HaarFinite.Marking
