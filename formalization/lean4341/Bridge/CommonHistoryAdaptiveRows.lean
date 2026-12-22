import Bridge.CommonHistoryAdaptivePrepared

/-!
# From masked successful rows to Prepared on a supplied history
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

open ECPoints.Curve ECPoints.Global.RelativeVariety ECPoints.Conductor.Primitive
open Selmer
open scoped Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (move : ℕ → Prop)
    (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (bad : ∀ v, IsBadPrime E p v → v ∈ ({p} ∪ T : PrimeSet))
    (hi : (ECPoints.Curve.residual E p).IsIrreducible)
    {d : ℕ} {H : Type} [Fintype H]
    (D : PreBits (MarkedSpace G X) H (TrialSlots m l r → Bool))
    (active good : H → Prop)

include bad

/-- The history and its weight can be supplied separately. The two
algebraic inputs are equality with the masked draw and a successful
prime trial for each active row. Inactive constant histories are allowed. -/
theorem prepared_rows
    (rows : ∀ h, good h →
      (¬active h ∧ ∀ b, dimension ℓ (family E p k hp ℓ) (D.draw h b) ≠ d) ∨
      ∃ (a : ↥(MarkedSpace G X))
        (u : TrialSlots m l r ↪ ↥(occupied X (reduced T (markedCoordinates p hp hG a))))
        (ready : BoxReady X (reduced T (markedCoordinates p hp hG a)))
        (x : tuple E p k ℓ move T hp hG a),
        (∀ b, D.draw h b = (rowMark E p k ℓ move T hp hG a u ready x b).val) ∧
        (dimension ℓ (family E p k hp ℓ) a.val = d ↔ active h) ∧
        ∀ hd : dimension ℓ (family E p k hp ℓ) a.val = d,
          PrimeTrials (rowDelta E p k ℓ move T hp hG a u x) hp
            (originalBasis E hp ℓ hi a.val hd) m l) :
    Prepared ℓ (family E p k hp ℓ) d m l D active good := by
  constructor
  · intro h hg b
    rcases rows h hg with ⟨hn,hb⟩|⟨a,u,ready,x,he,ha,_⟩
    · exact iff_of_false (hb b) hn
    · rw [he b,row_dimension E p k ℓ move T hp hG a u ready bad hi x b]
      exact ha
  · intro h hg ha
    rcases rows h hg with ⟨hn,_⟩|⟨a,u,ready,x,he,hact,trials⟩
    · exact (hn ha).elim
    obtain ⟨seen,code,profile,pres,shapes⟩ :=
      row_prepared E p k ℓ move T hp hG a u ready bad hi x (hact.mpr ha) (trials (hact.mpr ha))
    refine ⟨seen,code,fun b => ?_,fun b => ?_,shapes⟩
    · rw [he b]
      exact profile b
    · rw [he b]
      exact pres b

#print axioms prepared_rows

end Sites
end ECPoints.Exclusion.Pair
