import Bridge.CommonHistoryAdaptiveRow
import Bridge.PowerLocalBoxReads

/-!
# One fixed spare label supplies the auxiliary at all trials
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

variable (i : ↥(occupied X (reduced T (markedCoordinates p hp hG a))))
local notation "q₀" => occupant X (x₀) i
local notation "g₀" => Split.value (x₀) (q₀)
local notation "C₀" => Subgroup.zpowers (g₀)

theorem occupant_outside : (q₀) ∉ (S₀) := by
  intro e
  have h := Split.value_label (x₀) (occupant_spec X (x₀) i).1
  rw [Tame.labels,ite_eq_left e] at h
  exact Finset.notMem_empty _ h

/-- A single spare quiet prime with nontrivial projected inertia
suffices. Neither a movable slot nor a draw for this prime is required. -/
def quietLabel (bad : ∀ v, IsBadPrime E p v → v ∈ (S₀))
    (silent : MarkedData.width E p (q₀) = 0)
    (nontrivial : (C₀).map ℓ ≠ ⊥) : BaselineLabel E (ℓ.comp a.val.val) where
  q := (q₀)
  ramified := by
    apply (ramified_iff_image_ne_bot p k ℓ).mpr
    rw [(reads_marked p T hp hG a).image p k ℓ hG
      (Finset.mem_union_left _ (Finset.mem_singleton_self _)) (occupant_outside p T hp hG a i)]
    exact nontrivial
  quiet := by
    have off : ¬IsBadPrime E p (q₀) := fun h => occupant_outside p T hp hG a i (bad _ h)
    obtain ⟨hne,hgood⟩ := Pivot.covers_good E p off
    refine ⟨hne,hgood,?_⟩
    have h := (Marking.silent_iff E (q₀) 1).mpr silent
    rw [inv_one,one_mul,mul_one] at h
    exact (ECPoints.Curve.residual_silent_iff E p _).mp h
  split := by
    have pos := (Pivot.degree_pos_iff p k ℓ (C₀)).mpr nontrivial
    have hd := (C₀).card_map_dvd ℓ
    rw [Pivot.card_map,Nat.card_zpowers] at hd
    exact (dvd_pow_self _ pos.ne').trans (hd.trans (divides_label p T hp hG a i))

def extraLabel (bad : ∀ v, IsBadPrime E p v → v ∈ (S₀))
    (silent : MarkedData.width E p (q₀) = 0)
    (full : (C₀).map ℓ = ⊤) : BaselineLabel E (ℓ.comp a.val.val) :=
  quietLabel E p k ℓ T hp hG a i bad silent
    ((Pivot.degree_pos_iff p k ℓ (C₀)).mp (by
      rw [(Pivot.degree_full_iff p k ℓ (C₀)).mpr full]
      exact Nat.succ_pos _))

theorem rowValid_extra (large : 1 < X) (distinct : ∀ t, u t ≠ i)
    (bad : ∀ v, IsBadPrime E p v → v ∈ (S₀))
    (silent : MarkedData.width E p (q₀) = 0) (full : (C₀).map ℓ = ⊤) :
    (rowData E p k ℓ T hp hG a u (extraLabel E p k ℓ T hp hG a i bad silent full)).Valid :=
  rowValid E p k ℓ T hp hG a u _ large
    (fun t h => distinct t (occupant_injective X (x₀) large h))

#print axioms quietLabel
#print axioms rowValid_extra

end Sites
end ECPoints.Exclusion.Pair
