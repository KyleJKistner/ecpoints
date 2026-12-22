import Bridge.CommonHistoryAdaptiveTags

/-!
# Local switch conditions for arbitrary embedded slots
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

variable (bad : ∀ v, IsBadPrime E p v → v ∈ ({p} ∪ T : PrimeSet))
local notation "Δ₀" => rowDelta E p k ℓ move T hp hG a u

theorem rowDelta_lc (x : O₀) (t : TrialSlots m l r) : IsLocallyConstant ((Δ₀) x t) := by
  rw [rowDelta,← PatchingRow.projected,← PatchingRow.projected]
  exact ((PatchingRow.raw_lc _).comp ℓ).div ((PatchingRow.raw_lc _).comp ℓ)

include bad

theorem rowDelta_inertia (x : O₀) (t : TrialSlots m l r)
    (q : Nat.Primes) (hn : ¬Quiet E p q) (g : GLoc q) (hg : g ∈ inertia q) :
    (Δ₀) x t (North.loc q g) = 1 :=
  div_eq_one.mpr (rowInertia E p k ℓ move T hp hG a (u t) bad x q hn g hg)

/-- Only the containment of the bad places is required. Frozen positions
have ratio one, and a repeated prime in the two draws is harmless. -/
theorem rowLocal (x : O₀) : LocalSwitches E (ℓ.comp a.val.val) ((Δ₀) x) := by
  constructor
  · rintro t q ⟨g,hg,hn⟩
    exact Classical.byContradiction fun h =>
      hn (rowDelta_inertia E p k ℓ move T hp hG a u bad x t q h g hg)
  · intro t q hq g
    have hn : ¬Quiet E p q := by
      intro h
      obtain ⟨ha, hw⟩ := quiet_iff_width_zero.mp h
      exact hq.elim (fun ht => ht.2.2.ne' hw) ha
    apply local_eq_of_frob (q := q) (g := 1) (rowDelta_lc E p k ℓ move T hp hG a u x t)
      IsLocallyConstant.one (rowDelta_inertia E p k ℓ move T hp hG a u bad x t q hn) _ g
    exact div_eq_one.mpr (rowFrob E p k ℓ move T hp hG a (u t) x q
      (rowRetained E p k ℓ T hp hG a bad q hq))

#print axioms rowLocal

end Sites
end ECPoints.Exclusion.Pair
