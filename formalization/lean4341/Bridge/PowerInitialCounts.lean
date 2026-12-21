import Bridge.PowerInitial

/-!
# Separate the selected width-one count from the full count

No information about the effectiveness of still unexposed positions
is needed to specify the right hand side of the initial estimate.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 205000
namespace ECPoints.PowerLocal
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open ECPoints.Global.NorthBridge
open ECPoints.Local.Points
open Selmer Primitive ContinuousFibre ArithDual.Audit ResidualRows
open scoped Matrix Topology ECPoints.Tate Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
open Module ECPoints.PrimePowerSwitch
open scoped Classical
variable (d : ℕ) (K : Coef.Model p.val (p.val^(d+1)))
  (α : North.GQ →* Multiplicative (ZMod (p.val^(d+1))))

local notation "W" => localSpace E p q d α
local notation "U" => Curve.unramifiedAt E p q
local notation "k" => ZMod p
local notation "A" => Higher.tupleSel E p d (decoded p d α)

open MarkedData
local notation "C" => Multiplicative (ZMod (p.val^(d+1)))
variable (lcα : IsLocallyConstant α) (odd : 3 ≤ p.val)
open Filter
variable (T : Set Nat.Primes)
local notation "r" => Curve.restrictAt E p q
local notation "X" => stage E p d α T
local notation "Y" => stage E p d α (insert q T)
local notation "F" => retainedEffective E p d α

def effectiveFinset : Finset Nat.Primes := (effective_finite E p d α lcα odd).toFinset

local notation "Z" => effectiveFinset E p d α lcα odd

def widthCount (w : ℕ) := ((Z).filter (fun v => width E p v = w)).card
def maskedCount (w : ℕ) := ((Z).filter (fun v => v ∈ T ∧ width E p v = w)).card

include odd lcα in
theorem initial_unmasked :
    finrank (k) (X) ≤ c₃ E p +
      (widthCount E p d α lcα odd 1 - maskedCount E p d α lcα odd T 1) +
      2 * (widthCount E p d α lcα odd 2 - maskedCount E p d α lcα odd T 2) := by
  let Z₀ := (Z).filter (fun v => v ∉ T)
  have hz : ∀ v, v ∈ Z₀ ↔ v ∈ (F) \ T := fun v => by
    simp only [Z₀,effectiveFinset,Finset.mem_filter,Set.Finite.mem_toFinset,Set.mem_sdiff]
  have hw (w : ℕ) :
      (Z₀.filter (fun v => width E p v = w)).card =
        widthCount E p d α lcα odd w - maskedCount E p d α lcα odd T w := by
    let W₀ := (Z).filter (fun v => width E p v = w)
    have h₁ : W₀.filter (fun v => v ∉ T) = Z₀.filter (fun v => width E p v = w) := by
      ext v; simp only [Z₀,W₀,Finset.mem_filter,and_assoc,and_comm]
    have h₂ : W₀.filter (fun v => v ∈ T) = (Z).filter (fun v => v ∈ T ∧ width E p v = w) := by
      ext v; simp only [W₀,Finset.mem_filter,and_comm,and_left_comm]
    have e := Finset.card_filter_add_card_filter_not (s := W₀) (fun v => v ∈ T)
    rw [h₁,h₂] at e
    change _ = W₀.card - ((Z).filter (fun v => v ∈ T ∧ width E p v = w)).card
    omega
  have h := initial_counts E p d α lcα odd T Z₀ hz
  rw [hw,hw] at h
  exact h


include odd lcα in
theorem initial_bound :
    finrank (k) (X) ≤ c₃ E p +
      (widthCount E p d α lcα odd 1 - maskedCount E p d α lcα odd T 1) +
      2 * widthCount E p d α lcα odd 2 :=
  (initial_unmasked E p d α lcα odd T).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) _)

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.initial_unmasked
#print axioms ECPoints.PowerLocal.initial_bound
