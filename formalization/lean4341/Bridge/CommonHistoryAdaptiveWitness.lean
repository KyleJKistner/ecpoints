import Bridge.CommonHistoryAdaptiveWin

/-!
# A reached block supplies all inertia witnesses before its first draw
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

include valid in
theorem Data.witnesses (q : Block w l) (found : (S₀).found (trialOrder q) r x) :
    InertiaWitnesses E (η₀ x q) := by
  have won (i : ↥(earlier trialOrder q)) : test₀ x i.val (pick₀ x i.val) :=
    D.picked H hr b odd w q found i.val (Finset.mem_filter.mp i.property).2
  apply paired_witnesses
    (priorPlaces w q (D.earlierPicks H hr b odd w x q)) D.left (H.right x)
  · intro i
    exact (D.actual H hr b odd w _ _ (won i)).1
  · intro i j ne
    exact (D.apart H hr b odd w valid i.val j.val _ _
      (fun e => ne (Subtype.ext e.symm)) (won i) (won j)).2

include valid in
theorem Data.pending_witnesses (q : Block w l) (a : Fin r)
    (pending : (S₀).pending r (trialOrder q) a.val x) :
    InertiaWitnesses E (η₀ x q) :=
  D.witnesses H hr b odd w valid q pending.2.1

theorem Data.past_cover (q : Block w l) (a : Fin r) (x : Ω) (S : Finset Nat.Primes)
    (P : ℕ) (ramified : ∀ v, IsRamifiedAt v χ → v ∈ S ∨ v.val ∣ P)
    (left : ∀ t, D.left t ∈ S ∨ (D.left t).val ∣ P) :
    ∀ v ∈ U₀ x q a, v ∈ S ∨ v.val ∣ P ∨ v ∈ H.prefix x (spot w q a).val := by
  intro v hv
  rcases D.past_subset H hr b odd w q a x v hv with rfl|⟨t,rfl⟩|e
  · exact (ramified _ (D.L _).ramified).imp_right Or.inl
  · exact (left t).imp_right Or.inl
  · exact .inr (.inr e)

def Data.selected (x : Ω) : Block w l ↪ TrialSlots m l r where
  toFun q := spot w q (pick₀ x q)
  inj' := by
    intro q z h
    exact finProdFinEquiv.injective (congrArg Prod.fst
      ((trialPositions w.below l r).injective h))

theorem Data.selected_hit (found : (S₀).found (w.order*l) r x) (q : Block w l) :
    test₀ x q (pick₀ x q) := by
  obtain ⟨i,hi,chosen⟩ := found _ (finProdFinEquiv q).isLt
  let a : Fin r := ⟨i,hi⟩
  rw [D.chosen_eq H hr b odd w (q := q) (a := a) chosen]
  exact (D.hit H hr b odd w x q a).mp chosen.2.2

theorem Data.selected_eq (found : (S₀).found (w.order*l) r x) :
    D.selected H hr b odd w x = chosenSlots w.below (S₀) found := by
  ext q
  have e := D.chosen_eq H hr b odd w (q := q)
    (a := firstTrials (S₀) found (finProdFinEquiv q))
    (firstTrials_chosen (S₀) found (finProdFinEquiv q))
  exact congrArg Fin.val (congrArg (spot w q) e)

#print axioms Data.pending_witnesses
#print axioms Data.selected_hit
#print axioms Data.selected_eq

end Adaptive
end PairSchedule
end ECPoints.Conductor.HaarFinite
