import Bridge.CommonHistoryAdaptiveSearch

/-!
# A winning physical mark and its exact arithmetic consequences
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Reef North
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Curve
open Selmer Selmer.Primitive Selmer.SwitchRing ReadRing DualNumber TrivSqZeroExt ResidualRows Matrix
open scoped Classical Fin.CommRing ECPoints.Tate


open ECPoints.Global.Prime.Excision
open Selmer.SwitchRing.Frame (Two)
open ECPoints.Global.RelativeVariety Residues ECPoints.PrimePowerSwitch
open Selmer.SwitchRing.Frame.Arithmetic
open CommonHistory
open scoped Topology

namespace PairSchedule

namespace Adaptive
open ECPoints.Statement ECPoints.PowerLocal ECPoints.PowerLocal.Replacement
open ECPoints.Global.Prime.Excision
open scoped Classical


variable {G Ω J : Type} [CommGroup G] [Fintype G] {p : Nat.Primes}
    {k d m l r : ℕ} {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k}
    {ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))}
    (D : Data E χ ℓ m l r) (H : Stream G Ω J m l r) (hr : 0 < r)
    (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
    (odd : 2 < p.val) (w : Target d m)


local notation "S₀" => D.search H hr b odd w
local notation "test₀" => D.hits H hr b odd w
local notation "pick₀" => D.pick H hr b odd w
local notation "U₀" => D.past H hr b odd w
local notation "η₀" => D.signs H hr b odd w
variable {x : Ω}

theorem Data.actual (q : Block w l) (a : Fin r) (hit : test₀ x q a) :
    let t := spot w q a
    PrimitivePair E (D.delta H x t) (D.left t) (H.right x t) ∧
      Wins E χ q trialOrder (U₀ x q a) (η₀ x q) b odd (w.matrix p)
        (D.delta H x t) (D.left t) (H.right x t) := by
  obtain ⟨_,hd,_,primitive,_,wins⟩ := (D.hits_iff H hr b odd w x q a).mp hit
  have he : D.delta H x (spot w q a) =
      ℓ.comp (Orientation.conductor.factor (H.mark x (spot w q a)).1
        (H.mark x (spot w q a)).2 hd) / D.α (spot w q a) := by
    rw [Data.delta,projection_eq _ hd]
  dsimp only
  rw [he]
  exact ⟨primitive,wins⟩

theorem Data.off (q : Block w l) (a : Fin r) (hit : test₀ x q a) :
    let t := spot w q a
    H.right x t ∉ D.exclude (H.prefix x t.val) :=
  ((D.hits_iff H hr b odd w x q a).mp hit).1

theorem Data.past_subset (q : Block w l) (a : Fin r)
    (x : Ω) (v : Nat.Primes) (hv : v ∈ U₀ x q a) :
    v = (D.L (spot w q a)).q ∨
      (∃ t : TrialSlots m l r, v = D.left t) ∨
      v ∈ H.prefix x (spot w q a).val := by
  obtain h|h := Finset.mem_insert.mp hv
  · exact .inl h
  obtain ⟨i,hl|hright⟩ := (earlierPrimes_mem _ _ _ _).mp h
  · exact .inr (.inl ⟨_,hl⟩)
  exact .inr (.inr ((H.mem_prefix _ _ _).mpr
    ⟨_,spot_before w (Finset.mem_filter.mp i.property).2
      (D.earlierPicks H hr b odd w x q i) a,hright.symm⟩))

variable (valid : D.Valid)

include valid in
theorem Data.fresh (q : Block w l) (a : Fin r) (hit : test₀ x q a) :
    ¬IsRamifiedAt (H.right x (spot w q a)) χ :=
  fun ram => D.off H hr b odd w q a hit (valid.ramified _ _ ram)

include valid in
theorem Data.unseen (q : Block w l) (a : Fin r) (hit : test₀ x q a)
    (t : TrialSlots m l r) (lt : t.val < (spot w q a).val) :
    H.right x (spot w q a) ≠ H.right x t :=
  fun he => D.off H hr b odd w q a hit
    (valid.before _ ((H.mem_prefix _ _ _).mpr ⟨t,lt,he.symm⟩))

include valid in
theorem Data.apart (q z : Block w l) (a c : Fin r) (hne : q ≠ z)
    (hq : test₀ x q a) (hz : test₀ x z c) :
    let t := spot w q a
    let u := spot w z c
    (D.left t ≠ D.left u ∧ D.left t ≠ H.right x u) ∧
      (H.right x t ≠ D.left u ∧ H.right x t ≠ H.right x u) := by
  have strict : trialOrder q ≠ trialOrder z := fun h => hne (trialOrder_injective h)
  have ne : spot w q a ≠ spot w z c := by
    rcases lt_or_gt_of_ne strict with h|h
    · exact Fin.ne_of_val_ne (spot_before w h a c).ne
    · exact Fin.ne_of_val_ne (spot_before w h c a).ne'
  refine ⟨⟨fun h => ne (valid.distinct h), fun h => D.off H hr b odd w z c hz
    (h ▸ valid.inside _ _)⟩,fun h => D.off H hr b odd w q a hq
    (h.symm ▸ valid.inside _ _),?_⟩
  rcases lt_or_gt_of_ne strict with h|h
  · exact (D.unseen H hr b odd w valid z c hz _ (spot_before w h a c)).symm
  · exact D.unseen H hr b odd w valid q a hq _ (spot_before w h c a)

#print axioms Data.actual
#print axioms Data.apart
#print axioms Data.past_subset

end Adaptive
end PairSchedule
end ECPoints.Conductor.HaarFinite
