import Bridge.PowerTrialOffer
import Bridge.CommonHistoryAdaptiveLabel

/-!
# The success comparison at a specified pending step

Use only the past in the second tuple. Every part of the first tuple,
including the original coordinate in this very slot, stays fixed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7100

namespace ECPoints.Exclusion.Pair
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame Filter Topology
open ECPoints.PowerLocal.Box
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {I : Type}
  {S : PrimeSet} {X Y : ℝ} {p : Nat.Primes} {n : ℕ}


open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Global.NorthBridge
open FrobeniusAverage
namespace Sites

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (B : PrimeSet) (move : ℕ → Prop)

variable (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (a b : ↥(MarkedSpace G X))
local notation "m₀" => markedCoordinates p hp hG a
local notation "m₁" => markedCoordinates p hp hG b
local notation "x₀" => reduced T (m₀)
local notation "x₁" => reduced T (m₁)
local notation "B₀" => retained E p (x₀)

local notation "C₀" => code E p k ℓ (B₀) move
local notation "L₀" => label (C₀) X (x₀)

open PairSchedule PairSchedule.Adaptive ECPoints.PowerLocal.Replacement
open ECPoints.Global.RelativeVariety.Residues
open scoped ECPoints.Tate
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000
variable {m l r d : ℕ}
    (u : TrialSlots m l r ↪ ↥(occupied X (reduced T (markedCoordinates p hp hG a))))
    (L : BaselineLabel E (ℓ.comp a.val.val))
    (hr : 0 < r)
    (b₀ : Module.Basis (Fin d) (ZMod p)
      (Higher.tupleSel E p k (decode p k (ℓ.comp a.val.val))))
    (start : Prop) (flag : ℕ → PrimeSet → Prop) (w : Target d m)

local notation "S₀" => (Union.union (Singleton.singleton p) T : PrimeSet)
local notation "O₀" => tuple E p k ℓ move T hp hG a
local notation "D₀" => rowData E p k ℓ T hp hG a u L
local notation "H₀" => rowStream E p k ℓ move T hp hG a u start flag
local notation "search₀" => Adaptive.Data.search (D₀) (H₀) hr b₀ hp w
local notation "opts₀" => options E p k ℓ move T hp hG a


variable (D : ℕ)

def available : Prop :=
  ∀ (q : Block w l) (j : Fin r) (U R : PrimeSet)
    (η : ↥(ECPoints.Conductor.HaarFinite.earlier trialOrder q) → ProfileChar p k),
    (∀ v ∈ U, v ∈ (S₀) ∨ v.val ∣ kwConductor (ECPoints.Statement.fixedField a.val) ∨ v ∈ R) →
    InertiaWitnesses E η → ¬ flag (spot w q j).val R →
    let t := spot w q j
    1 / (2 * (D:ℝ)) ≤ prob (fun z : ↥((opts₀) (u t)) =>
      z.val.1 ∉ (D₀).exclude R ∧
      serves E (ℓ.comp a.val.val) q trialOrder U η b₀ hp ℓ
        (D₀).B ((D₀).z t) ((D₀).left t) ((D₀).α t) (w.matrix p) z.val)

local notation "usable₀" => available E p k ℓ move T hp hG a u L b₀ flag w D

theorem row_offers (valid : (D₀).Valid) (supply : usable₀) :
    Row.offers (search₀) (w.order * l) r D := by
  intro i hi j hj x hx ok
  obtain ⟨q,hq⟩ := finProdFinEquiv.surjective (⟨i,hi⟩ : Fin (w.order*l))
  have he : trialOrder q = i := congrArg Fin.val hq
  subst i
  let t := spot w q (⟨j,hj⟩ : Fin r)
  let U := (D₀).past (H₀) hr b₀ hp w x q ⟨j,hj⟩
  let η := (D₀).signs (H₀) hr b₀ hp w x q
  let R := (H₀).prefix x t.val
  have hs : ∀ v ∈ U, v ∈ (S₀) ∨
      v.val ∣ kwConductor (ECPoints.Statement.fixedField a.val) ∨ v ∈ R :=
    (D₀).past_cover (H₀) hr b₀ hp w q ⟨j,hj⟩ x (S₀) _
      (fun v h => .inr (divides p hp hG a ℓ v h))
      (fun z => .inr (original_divides p T hp hG a (u z)))
  have hw : InertiaWitnesses E η :=
    (D₀).pending_witnesses (H₀) hr b₀ hp w valid q ⟨j,hj⟩ hx
  have hexc : ¬ flag t.val R := by
    unfold R
    rw [row_prefix]
    exact ok
  refine ⟨rowPast u t.val,u t,row_out u t,row_past E p k ℓ move T hp hG a u start flag t.val,
    _,supply q ⟨j,hj⟩ U R η hs hw hexc,?_⟩
  intro y same good
  have hagree := row_agree E p k ℓ move T hp hG a u start flag t.val x y same.symm
  exact ((D₀).redraw_hit (H₀) hr b₀ hp w q ⟨j,hj⟩ hagree).mpr good

end Sites
end ECPoints.Exclusion.Pair

#print axioms ECPoints.Exclusion.Pair.Sites.row_offers
