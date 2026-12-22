import Bridge.CommonHistoryAdaptiveWitness

/-!
# Successful searches give the arithmetic trial arrays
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

variable (valid : D.Valid)

def Data.schedule (valid : D.Valid) (found : (S₀).found (w.order*l) r x) :
    PairSchedule E (D.delta H x) (D.selected H hr b odd w x) where
  left := D.left
  right := H.right x
  clean q := (D.actual H hr b odd w q _ (D.selected_hit H hr b odd w found q)).1
  apart q z ne := D.apart H hr b odd w valid q z _ _ ne
    (D.selected_hit H hr b odd w found q) (D.selected_hit H hr b odd w found z)

include valid in
theorem Data.prime_trials
    (found : ∀ w : Target d m, (D.search H hr b odd w).found (w.order*l) r x) :
    PrimeTrials (D.delta H x) odd b m l := by
  intro w
  let C := D.schedule H hr b odd w valid (found w)
  refine ⟨D.selected H hr b odd w x,trialOrder,C,
    fun q => D.L (D.selected H hr b odd w x q), trialOrder_injective, ?_⟩
  refine ⟨fun q => valid.label _,fun q => ?_,fun q => ?_⟩
  · exact D.fresh H hr b odd w valid q _ (D.selected_hit H hr b odd w (found w) q)
  · exact (D.actual H hr b odd w q _ (D.selected_hit H hr b odd w (found w) q)).2

theorem Data.redraw_hit (q : Block w l) (a : Fin r) {y : Ω}
    (h : H.Agree (spot w q a).val x y) :
    let t := spot w q a
    ((S₀).trial (trialOrder q) a.val y).hit ↔ H.right y t ∉ D.exclude (H.prefix x t.val) ∧
      serves E χ q trialOrder (U₀ x q a) (η₀ x q) b odd ℓ
        D.B (D.z t) (D.left t) (D.α t) (w.matrix p) (H.mark y t) := by
  obtain ⟨past,signs⟩ := D.strict H hr b odd w q a h
  dsimp only
  rw [H.same h,past,signs]
  exact D.hit_iff H hr b odd w y q a

#print axioms Data.prime_trials
#print axioms Data.redraw_hit

end Adaptive
end PairSchedule
end ECPoints.Conductor.HaarFinite
