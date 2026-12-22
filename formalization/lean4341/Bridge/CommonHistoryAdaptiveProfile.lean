import Bridge.CommonHistoryAdaptiveLocal

/-!
# Common profile and exact integral presentation for each masked redraw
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

open ECPoints.Curve ECPoints.Global.RelativeVariety
open ECPoints.Conductor.Primitive
open scoped Fin.CommRing
variable (ready : BoxReady X (reduced T (markedCoordinates p hp hG a)))

variable (bad : ∀ v, IsBadPrime E p v → v ∈ ({p} ∪ T : PrimeSet))
local notation "Δ₀" => rowDelta E p k ℓ move T hp hG a u
local notation "M₀" => rowMark E p k ℓ move T hp hG a u ready
variable (hi : (ECPoints.Curve.residual E p).IsIrreducible)

include ready bad

theorem row_profile (x : O₀) (bits : TrialSlots m l r → Bool) :
    profileOf E p k (ℓ.comp ((M₀) x bits).val.val) =
      profileOf E p k (ℓ.comp a.val.val) := by
  have aux (g : GQ) (hg : ∀ t, (Δ₀) x t g = 1) :
      ℓ (((M₀) x bits).val.val g) = ℓ (a.val.val g) := by
    change ℓ.comp ((M₀) x bits).val.val g = ℓ.comp a.val.val g
    rw [row_character,MonoidHom.mul_apply,MonoidHom.finsetProd_apply,Finset.prod_eq_one,mul_one]
    intro t _
    rw [MonoidHom.pow_apply, hg t, one_pow]
  apply marked_profile_eq_of_labels E ℓ
  · intro q hq g hg
    have hn : ¬ Quiet E p q := by
      intro h
      obtain ⟨ha,hw⟩ := quiet_iff_width_zero.mp h
      exact hq.elim ha (fun ht => ht.ne' hw)
    exact aux _ fun t => rowDelta_inertia E p k ℓ move T hp hG a u bad x t q hn g hg
  · intro q hq
    exact aux _ fun t => (rowLocal E p k ℓ move T hp hG a u bad x).fixed t q hq _

include hi

theorem row_framed (x : O₀) {d : ℕ}
    (hd : dimension ℓ (family E p k hp ℓ) a.val = d) :
    Nonempty (FramedFamily E hp ℓ a.val (fun bits => ((M₀) x bits).val)
      ((Δ₀) x) d (originalBasis E hp ℓ hi a.val hd)) :=
  framed_switches E hp ℓ hi a.val _ _
    (rowDelta_lc E p k ℓ move T hp hG a u x)
    (rowLocal E p k ℓ move T hp hG a u bad x)
    (row_character E p k ℓ move T hp hG a u ready x)
    (originalBasis E hp ℓ hi a.val hd)

/-- No successful search or distinct redraw is needed here. -/
theorem row_dimension (x : O₀) (bits : TrialSlots m l r → Bool) :
    dimension ℓ (family E p k hp ℓ) ((M₀) x bits).val =
      dimension ℓ (family E p k hp ℓ) a.val := by
  obtain ⟨W⟩ := row_framed E p k ℓ move T hp hG a u ready bad hi x rfl
  exact W.dim bits

#print axioms row_profile
#print axioms row_dimension

end Sites
end ECPoints.Exclusion.Pair
