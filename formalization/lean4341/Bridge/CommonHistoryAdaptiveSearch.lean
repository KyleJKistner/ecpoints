import Bridge.CommonHistoryAdaptivePrefix

/-!
# Adaptive search and exact per-step hit criterion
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


def Data.hitAt (i u : ℕ) (x : Ω) : Prop :=
  ∃ (q : Block w l) (a : Fin r), trialOrder q = i ∧ a.val = u ∧ D.hits H hr b odd w x q a

/-- Repeated right primes, and right primes already present in the
baseline, are just misses. There is no additional collision discard. -/
def Data.search : Trials.Search Ω J where
  enter := H.enter
  seen i u := H.seen (u+r*i)
  trial i u x := ⟨H.exceptional (u+r*i) x,False,D.hitAt H hr b odd w i u x⟩

local notation "S₀" => D.search H hr b odd w

theorem Data.hit (x : Ω) (q : Block w l) (a : Fin r) :
    ((S₀).trial (trialOrder q) a.val x).hit ↔ D.hits H hr b odd w x q a := by
  constructor
  · rintro ⟨z,c,hq,ha,h⟩
    obtain rfl := trialOrder_injective hq
    obtain rfl := Fin.ext ha
    exact h
  · exact fun h => ⟨q,a,rfl,rfl,h⟩

theorem Data.hit_iff (x : Ω) (q : Block w l) (a : Fin r) :
    let t := spot w q a
    ((S₀).trial (trialOrder q) a.val x).hit ↔ H.right x t ∉ D.exclude (H.prefix x t.val) ∧
      serves E χ q trialOrder (D.past H hr b odd w x q a)
        (D.signs H hr b odd w x q) b odd ℓ
        D.B (D.z t) (D.left t) (D.α t) (w.matrix p) (H.mark x t) :=
  (D.hit H hr b odd w x q a).trans (D.hits_iff H hr b odd w x q a)

theorem Data.hitAt_prefix {i u n : ℕ} {x y : Ω} (h : H.Agree n x y) (lt : u+r*i < n) :
    D.hitAt H hr b odd w i u x = D.hitAt H hr b odd w i u y := by
  unfold Data.hitAt
  apply propext
  refine exists_congr fun q => exists_congr fun a => and_congr_right fun hi =>
    and_congr_right fun hu => ?_
  exact iff_of_eq (D.same_hit H hr b odd w q a h (by rw [spot_val,hi,hu]; exact lt))

theorem Data.adapted (known : H.Known) :
    (S₀).Adapted (w.order * l) r := by
  intro i hi u hu x y h
  let t := trialPositions w.below l r (⟨i,hi⟩,⟨u,hu⟩)
  have he := known.record t x y h
  obtain ⟨enter,flags⟩ := known.flags t x y h
  refine ⟨enter,flags _ le_rfl,?_⟩
  intro s c before
  have ht : c+r*s < t.val := by
    change c + r * s < u + r * i
    rcases before with ⟨hs,hc⟩|⟨rfl,hc⟩
    · have z := Nat.mul_le_mul_left r hs
      change r * (s+1) ≤ r*i at z
      rw [Nat.mul_add,Nat.mul_one] at z
      omega
    · omega
  change Trials.Trial.mk (H.exceptional _ x) False (D.hitAt H hr b odd w s c x) =
    Trials.Trial.mk (H.exceptional _ y) False (D.hitAt H hr b odd w s c y)
  rw [propext (flags _ ht.le),D.hitAt_prefix H hr b odd w he ht]

theorem Data.chosen_eq {x : Ω} {q : Block w l} {a : Fin r}
    (h : (S₀).chosen (trialOrder q) a.val x) :
    D.pick H hr b odd w x q = a := by
  rw [D.pick_eq]
  exact firstHit_of_chosen hr a ((D.hit H hr b odd w x q a).mp h.2.2)
    (fun i hi e => (h.1 i.val hi).2 ((D.hit H hr b odd w x q i).mpr e))

theorem Data.picked {x : Ω} (q : Block w l)
    (h : (S₀).found (trialOrder q) r x)
    (z : Block w l) (before : trialOrder z < trialOrder q) :
    D.hits H hr b odd w x z (D.pick H hr b odd w x z) := by
  obtain ⟨i,hi,chosen⟩ := h _ before
  let a : Fin r := ⟨i,hi⟩
  rw [D.chosen_eq H hr b odd w (q := z) (a := a) chosen]
  exact (D.hit H hr b odd w x z a).mp chosen.2.2

#print axioms Data.adapted
#print axioms Data.chosen_eq
#print axioms Data.picked

end Adaptive
end PairSchedule
end ECPoints.Conductor.HaarFinite
