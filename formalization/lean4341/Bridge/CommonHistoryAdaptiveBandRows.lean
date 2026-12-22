import Bridge.CommonHistoryAdaptiveBand

/-!
# Prepared on actual pairs with a recorded fixed auxiliary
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

open ECPoints.Curve ECPoints.Global.RelativeVariety
open Selmer
open scoped Fin.CommRing
set_option synthInstance.maxHeartbeats 420000

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (move : ℕ → Prop)
    (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (C : Subgroup G) (hi : (ECPoints.Curve.residual E p).IsIrreducible)
    (d m l r : ℕ)
local notation "N₀" => ((m-1)*l*r)
local notation "A₀" => Subtype (fun φ => φ ∈ MarkedSpace G X)
local notation "R₀" => record E p k ℓ move T hp hG
local notation "room₀" => room E p k ℓ T hp hG C (N₀) X
local notation "χ₀" => family E p k hp ℓ

variable (a b : ↥(MarkedSpace G X))
    (h : room E p k ℓ T hp hG C ((m-1)*l*r) X a)
local notation "x₀" => reduced T (markedCoordinates p hp hG a)
local notation "O₀" => tuple E p k ℓ move T hp hG a
local notation "u₀" => used C ((R₀) a) (N₀) (And.right h move)
local notation "e₀" => redrawEquiv E p k ℓ move T hp hG a (And.left h)

variable (bad : ∀ v, IsBadPrime E p v → v ∈ ({p} ∪ T : PrimeSet))
    (full : C.map ℓ = ⊤)

local notation "j₀" => spare C ((R₀) a) (N₀) (And.right h move)

/-- The last of the first N+1 recorded bands supplies the old auxiliary.
This band never appears in the tuple of trial slots. -/
def band_spare : BaselineLabel E (ℓ.comp a.val.val) :=
  extraLabel E p k ℓ T hp hG a (j₀) bad
    (spare_pivot E p k ℓ move T hp hG a C (N₀) (h.2 move)).1
    (by rw [(spare_pivot E p k ℓ move T hp hG a C (N₀) (h.2 move)).2,full])

theorem bandValid :
    (rowData E p k ℓ T hp hG a (u₀)
      (band_spare E p k ℓ move T hp hG C m l r a h bad full)).Valid :=
  rowValid E p k ℓ T hp hG a (u₀) _ h.1.large
    (different_primes E p k ℓ move T hp hG a C (N₀) (h.2 move) h.1.large)

include full in
theorem bandEligible (active : ∀ i, move i) :
    ∀ t, move ((u₀) t).val ∧ MarkedData.width E p (occupant X (x₀) ((u₀) t)) = 0 ∧
      (Subgroup.zpowers (Split.value (x₀) (occupant X (x₀) ((u₀) t)))).map ℓ = ⊤ := by
  intro t
  have pvt := used_pivot E p k ℓ move T hp hG a C (N₀) (h.2 move) t
  exact ⟨active _,pvt.1,by rw [pvt.2,full]⟩

#print axioms bandValid
#print axioms bandEligible

variable [Fintype ↥(MarkedSpace G X)]
    (D : PreBits (MarkedSpace G X) (↥(MarkedSpace G X) × ↥(MarkedSpace G X))
      (TrialSlots m l r → Bool))

/-- No law or weight is assumed beyond the supplied PreBits data. -/
def bandMatches : Prop :=
  ∀ (a : A₀) (h : (room₀) a)
    (x : tuple E p k ℓ move T hp hG a) (bits : TrialSlots m l r → Bool),
    D.draw (a,((redrawEquiv E p k ℓ move T hp hG a h.1) x).val) bits =
      (rowMark E p k ℓ move T hp hG a (used C ((R₀) a) (N₀) (h.2 move))
        h.1 x bits).val

include bad in
theorem band_prepared (matches₀ : bandMatches E p k ℓ move T hp hG C m l r D) :
    Prepared ℓ (χ₀) d m l D
      (fun z => dimension ℓ (χ₀) z.1.val = d)
      (bandGood E p k ℓ move T hp hG C hi d m l r) := by
  apply prepared_rows E p k ℓ move T hp hG bad hi D
  rintro ⟨a,b⟩ ⟨h,_,e,pass⟩
  let c := redrawEquiv E p k ℓ move T hp hG a h.1
  let x := c.symm ⟨b,e⟩
  refine Or.inr ⟨a,used C ((R₀) a) (N₀) (h.2 move),h.1,x,?_,Iff.rfl,pass⟩
  have eq : (c x).val = b := congrArg Subtype.val (c.apply_symm_apply ⟨b,e⟩)
  intro bits
  have hb := matches₀ a h x bits
  rw [show ((redrawEquiv E p k ℓ move T hp hG a h.1) x).val = b from eq] at hb
  exact hb

#print axioms band_prepared

end Sites
end ECPoints.Exclusion.Pair
