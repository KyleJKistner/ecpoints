import Bridge.CommonHistoryAdaptiveStream
import Bridge.PowerCellHeight

/-!
# The switched character data are defined on the fixed baseline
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

open PairSchedule PairSchedule.Adaptive ECPoints.PowerLocal.Replacement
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

variable (L : BaselineLabel E (ℓ.comp a.val.val))

/-- The auxiliary is a single fixed baseline prime. The right side
of each switch remains entirely absent from this structure. -/
def rowData : Adaptive.Data E (ℓ.comp a.val.val) ℓ m l r where
  B := retained E p (x₀)
  left t := occupant X (x₀) (u t)
  α t := ℓ.comp (Orientation.conductor.factor (occupant X (x₀) (u t))
    (Split.value (x₀) (occupant X (x₀) (u t))) (divides_label p T hp hG a (u t)))
  z t := tameReading p k ℓ (B₀) (observed p T hp hG a (u t))
  L _ := L
  exclude R := Packet.exposed (S₀) a R

local notation "D₀" => rowData E p k ℓ T hp hG a u L

theorem row_charge_pos (R : PrimeSet) : 0 < charge a R := by
  apply Finset.prod_pos
  intro i hi
  rcases Finset.mem_union.mp hi with h|h
  · exact (Nat.prime_of_mem_primeFactors h).pos
  · obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp h
    exact q.property.pos

include hp hG in
theorem row_exposed (R : PrimeSet) (v : Nat.Primes)
    (h : v.val ∣ kwConductor (ECPoints.Statement.fixedField a.val) ∨ v ∈ R) :
    v ∈ Packet.exposed (S₀) a R :=
  (Packet.mem_exposed a R (row_charge_pos a R) v).mpr
    (.inr (covers p hp hG a R v h))

theorem rowValid (large : 1 < X)
    (off : ∀ t, occupant X (reduced T (markedCoordinates p hp hG a)) (u t) ≠ L.q) :
    (D₀).Valid where
  distinct := (occupant_injective X (x₀) large).comp u.injective
  label := off
  inside R t := row_exposed p T hp hG a R _ (.inl (original_divides p T hp hG a (u t)))
  before R _ h := row_exposed p T hp hG a R _ (.inr h)
  ramified R v hv := row_exposed p T hp hG a R _ (.inl (divides p hp hG a ℓ v hv))

#print axioms rowValid

end Sites
end ECPoints.Exclusion.Pair
