import Bridge.PowerCellInputs
import Bridge.PowerLocalPivotGenerator

/-!
# Order and projected order of an occupied full-image coordinate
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


variable (ready : BoxReady X (reduced T (markedCoordinates p hp hG a)))
    (i : ↥(occupied X (reduced T (markedCoordinates p hp hG a))))
local notation "q₀" => occupant X (x₀) i
local notation "g₀" => Split.value (x₀) (q₀)
local notation "S₀" => (Union.union (Singleton.singleton p) T : PrimeSet)
local notation "Z₀" => tameReading p k ℓ (B₀) (observed p T hp hG a i)


open ECPoints.PowerLocal.Replacement
local notation "D₀" => Subgroup.zpowers (g₀)

theorem height_of_full (full : (D₀).map ℓ = ⊤)
    {g : ℕ} (size : Nat.card G ≤ p.val ^ g) :
    ∃ n < g, k ≤ n ∧ InertiaType ℓ (D₀) n k := by
  have h : (g₀) ≠ 1 := (Split.value_ne_one_iff _ _).mpr (occupant_spec X (x₀) i).1
  have hc : (D₀) ∈ cyclicSubgroups G :=
    (mem_cyclicSubgroups G).mpr ⟨fun e => h (Subgroup.mem_bot.mp
      (e ▸ Subgroup.mem_zpowers (g₀))),inferInstance⟩
  obtain ⟨n,o⟩ := Pivot.cyclic_card p (D₀) hG hc
  have bound₁ := (Nat.card_le_card_of_injective _ (D₀).subtype_injective).trans size
  rw [o] at bound₁
  have bound₂ := Pivot.degree_le_height p k ℓ (D₀) o
  have e := (Pivot.degree_full_iff p k ℓ (D₀)).mpr full
  rw [e] at bound₂
  refine ⟨n,(Nat.pow_le_pow_iff_right p.property.one_lt).mp bound₁,
    Nat.le_of_succ_le_succ bound₂, inferInstance,o,?_⟩
  rw [Pivot.card_map,e]

end Sites
end ECPoints.Exclusion.Pair

#print axioms ECPoints.Exclusion.Pair.Sites.height_of_full
