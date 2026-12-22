import Bridge.CommonHistoryAdaptivePrime
import Bridge.PowerCellPrefix
import Bridge.PowerTrialLaw

/-!
# Actual row observations and the past in the redraw product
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

open PairSchedule PairSchedule.Adaptive
open ECPoints.Global.RelativeVariety.Residues
open scoped ECPoints.Tate
variable {m l r : ℕ}

def rowPast [DecidableEq I] (u : TrialSlots m l r ↪ I) (n : ℕ) : Finset I :=
  (Finset.univ.filter (fun t : TrialSlots m l r => t.val < n)).image u

theorem row_past_mem [DecidableEq I] (u : TrialSlots m l r ↪ I) (n : ℕ)
    (t : TrialSlots m l r) : u t ∈ rowPast u n ↔ t.val < n := by
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
    obtain rfl := u.injective e
    exact (Finset.mem_filter.mp hi).2
  · intro h
    exact Finset.mem_image_of_mem u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem row_out [DecidableEq I] (u : TrialSlots m l r ↪ I) (t : TrialSlots m l r) :
    u t ∉ rowPast u t.val := mt (row_past_mem u _ t).mp (lt_irrefl _)
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (move : ℕ → Prop)

variable (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (a : ↥(MarkedSpace G X))
local notation "m₀" => markedCoordinates p hp hG a
local notation "x₀" => reduced T (m₀)
local notation "B₀" => retained E p (x₀)




variable (u : TrialSlots m l r ↪ ↥(occupied X (reduced T (markedCoordinates p hp hG a))))
local notation "S₀" => (Union.union (Singleton.singleton p) T : PrimeSet)
local notation "O₀" => tuple E p k ℓ move T hp hG a

variable (start : Prop) (flag : ℕ → PrimeSet → Prop)

/-- Keep the previously exposed coordinates and fill every other
coordinate with the actual left mark. This gives a finite observation
type without any new encoding or arithmetic support assumptions. -/
def rowStream : Adaptive.Stream G (O₀) (O₀) m l r where
  mark x t := (x (u t)).val
  seen n x i := if i ∈ rowPast u n then x i else
    ⟨observed p T hp hG a i, original_mem E p k ℓ move T hp hG a i⟩
  exceptional n x := flag n (selected E p k ℓ move T hp hG a x (rowPast u n))
  enter _ := start

local notation "H₀" => rowStream E p k ℓ move T hp hG a u start flag

theorem row_past (n : ℕ) :
    Selmer.Exposure.Past (rowPast u n) ((H₀).seen n) := by
  intro x y h
  funext i
  by_cases e : i ∈ rowPast u n
  · simp only [rowStream,e,↓reduceIte,h i e]
  · simp only [rowStream,e,↓reduceIte]

theorem row_prefix (x : O₀) (n : ℕ) :
    (H₀).prefix x n = selected E p k ℓ move T hp hG a x (rowPast u n) := by
  rw [selected,rowPast,Finset.image_image]
  rfl

theorem row_agree (n : ℕ) (x y : O₀) (h : (H₀).seen n x = (H₀).seen n y) :
    (H₀).Agree n x y := by
  intro t ht
  have m := (row_past_mem u n t).mpr ht
  have e : x (u t) = y (u t) := by
    simpa only [rowStream,m,↓reduceIte] using congrFun h (u t)
  exact congrArg Subtype.val e

theorem rowKnown : (H₀).Known where
  record t x y := row_agree E p k ℓ move T hp hG a u start flag t.val x y
  flags t x y h := by
    have e := row_agree E p k ℓ move T hp hG a u start flag t.val x y h
    refine ⟨Iff.rfl,?_⟩
    intro n hn
    have eq := (H₀).same ((H₀).lower e hn)
    rw [row_prefix,row_prefix] at eq
    exact iff_of_eq (congrArg (flag n) eq)

#print axioms row_past
#print axioms rowKnown
#print axioms row_prefix

end Sites
end ECPoints.Exclusion.Pair
