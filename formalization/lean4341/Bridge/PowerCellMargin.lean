import Bridge.PowerCellHeight
import Bridge.PowerThinMarked

/-!
# Conditional mass inside the actual one-coordinate redraw

The denominator counts every generator and every admissible prime of the original cell.
Only the numerator avoids previously exposed primes.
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


def successful : Finset (Nat.Primes × G) :=
  (J₀).filter fun t => t.1 ∉ (F₀) ∧ (test₀) t

local notation "wins₀" => successful E p k ℓ move T hp hG a i q r U R η b₀ V

variable {D : ℕ} {W : RationalLaw D} {hD : 2 ≤ D} {g d₀ : ℕ}

include ready in
theorem success_margin (active : move i.val) (silent : MarkedData.width E p (q₀) = 0)
    (full : (D₀).map ℓ = ⊤) (size : Nat.card G ≤ p.val ^ g)
    (bad : ∀ v, IsBadPrime E p v → v ∈ (S₀))
    (hU : ∀ v ∈ U, v ∈ (S₀) ∨ v.val ∣ kwConductor (ECPoints.Statement.fixedField a.val) ∨ v ∈ R)
    (uniform : Packet.IntervalReady W (S₀) hD g d₀ (S₀).card E p X)
    (safe : clear (W.family (S₀) hD) Limits.threshold X (charge a R))
    (cap : fieldCap p g d₀ ≤ D) (thick : Tame.Thin.all_occupied X (x₀))
    (hi : (ECPoints.Curve.residual E p).IsIrreducible)
    (wit : InertiaWitnesses E η) (shape : Shape j V)
    {dmax : ℕ} (hd : d ≤ dmax) (hsize : recordCap p j l dmax ≤ d₀) :
    0 < ((wins₀).card : ℝ) ∧
      ((J₀).card : ℝ) ≤ 2 * (d₀:ℝ) * ((wins₀).card : ℝ) := by
  obtain ⟨n,hn,hk,ht⟩ := height_of_full p k ℓ T hp hG a i full size
  have aux := actual_auxiliary E p k ℓ move T hp hG a ready i active silent ht hk bad
  have sub : (S₀) ⊆ (F₀) := Finset.subset_union_left
  have mem : (q₀) ∈ (F₀) := (Packet.mem_exposed a R safe.1 (q₀)).mpr
    (.inr (covers p hp hG a R _ (.inl (original_divides p T hp hG a i))))
  obtain ⟨incl,pos,h⟩ := all_slots E (ℓ.comp a.val.val) q r U η b₀ hp ℓ ht hk (B₀) (Z₀)
    (q₀) (α₀) V aux a R hG rfl bad (covered E p T hp hG a) hU uniform safe hn cap
    (S₀) sub (thick _ i.property) (bound_actual E p T hp hG a ready) mem hi wit shape hd hsize
  rw [← options_eq E p k ℓ move T hp hG a ready i active silent] at incl h
  have hs : (Marking.slot E p k ℓ (D₀) (B₀) (Z₀) (F₀)
      (Intervals.a X i.val) (Intervals.b X i.val)).filter (test₀) ⊆ (wins₀) := by
    rintro ⟨w,u⟩ hw
    obtain ⟨hw₁,hw₂⟩ := Finset.mem_filter.mp hw
    have outside := (Finset.mem_sdiff.mp ((Marking.mem_slot E _ _ _ _ _ _ _).mp hw₁).1).2
    exact Finset.mem_filter.mpr ⟨incl hw,outside,hw₂⟩
  have le := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card hs)
  exact ⟨pos.trans_le le,h.trans (mul_le_mul_of_nonneg_left le (by positivity))⟩

end Sites
end ECPoints.Exclusion.Pair

#print axioms ECPoints.Exclusion.Pair.Sites.success_margin
