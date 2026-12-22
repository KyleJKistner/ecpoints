import Bridge.PowerTrialLaw
import Bridge.PowerCellMargin

/-!
# A successful subset gives the archive's per-attempt rate
-/
noncomputable section
set_option autoImplicit false

namespace ECPoints.Exclusion.Pair.Row
open ECPoints.PowerLocal.Conditioning
open scoped Classical

theorem chance {A : Type} {s t : Finset A} {D : ℕ} (sub : t ⊆ s)
    (pos : 0 < (t.card : ℝ)) (margin : (s.card:ℝ) ≤ 2 * (D:ℝ) * t.card) :
    1 / (2 * (D:ℝ)) ≤ prob (fun u : ↥s => u.val ∈ t) := by
  let e : {u : ↥s // u.val ∈ t} ≃ ↥t :=
    { toFun := fun u => ⟨u.val.val,u.property⟩
      invFun := fun u => ⟨⟨u.val,sub u.property⟩,u.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hs := pos.trans_le (Nat.cast_le.mpr (Finset.card_le_card sub))
  have hd : 0 < 2 * (D:ℝ) := pos_of_mul_pos_left (hs.trans_le margin) pos.le
  rw [prob,Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [div_le_div_iff₀ hd hs,one_mul,mul_comm]
  exact margin

end ECPoints.Exclusion.Pair.Row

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

open ECPoints.Global.RelativeVariety.Residues
open PairSchedule ECPoints.Curve.Record
open scoped ECPoints.Tate
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 360000

variable {j l d : ℕ} (q : Fin j × Fin l) (r : Fin j × Fin l → ℕ)
    (U R : PrimeSet) (η : ↥(ECPoints.Conductor.HaarFinite.earlier r q) → ProfileChar p k)
    (b₀ : Module.Basis (Fin d) (ZMod p)
      (Higher.tupleSel E p k (decode p k (ℓ.comp a.val.val)))) (V : ResidualMatrix p d)

local notation "α₀" => ℓ.comp (Orientation.conductor.factor (q₀) (g₀)
  (divides_label p T hp hG a i))
local notation "F₀" => Packet.exposed (S₀) a R
local notation "J₀" => options E p k ℓ move T hp hG a i
local notation "test₀" => serves E (ℓ.comp a.val.val) q r U η b₀ hp ℓ (B₀) (Z₀) (q₀) (α₀) V


local notation "wins₀" => successful E p k ℓ move T hp hG a i q r U R η b₀ V

theorem offer {D : ℕ} (h : 0 < ((wins₀).card : ℝ) ∧
    ((J₀).card : ℝ) ≤ 2 * (D:ℝ) * ((wins₀).card : ℝ)) :
    1 / (2 * (D:ℝ)) ≤ prob (fun u : ↥(J₀) => u.val.1 ∉ (F₀) ∧ (test₀) u.val) := by
  have sub : (wins₀) ⊆ (J₀) := Finset.filter_subset _ _
  have hc := Row.chance sub h.1 h.2
  refine hc.trans (le_of_eq ?_)
  apply congrArg prob
  funext u
  exact propext ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨u.property,h⟩⟩

end Sites
end ECPoints.Exclusion.Pair

#print axioms ECPoints.Exclusion.Pair.Row.chance
#print axioms ECPoints.Exclusion.Pair.Sites.offer
