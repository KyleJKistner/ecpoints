import Bridge.ProcyclicTiltModeUniform
import Bridge.ProcyclicTiltEndpointScope

/-!
# Every frequency and every old class on an actual prefix have the required support
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes
open Filter Finset
open scoped Topology Classical



open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000


open ECPoints.Exclusion ECPoints.Drift
open ECPoints.Curve.Record (Cycle UnramClass classes)
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ}
variable [Fintype ↥(MarkedSpace G X)] (K : Key G p d)
local notation "H₂" => Tilt.Record.panel p d π E S hp hG hb (X := X) K
variable (x : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K)) (i : Fin K.m)
local notation "R₃" => Tree.Ordered.schedule (H₂) x
local notation "N₃" => kwConductor (fixedField x.val.val)
local notation "r₃" => reduced S (markedCoordinates p hp hG x.val)
local notation "k₃" => PowerLocal.Pivot.degree p d π (K.C i)
local notation "ξ₃" => Schedule.prior (R₃) i
local notation "S₃" => (singleton p ∪ S : PrimeSet)
local notation "a₈" => Intervals.a X (K.band i)
local notation "b₈" => Intervals.b X (K.band i)

theorem height_lt {n : ℕ} (order : Nat.card (K.C i) = p.val ^ (n+1)) : n < Nat.card G := by
  have h := Nat.card_le_card_of_injective _ (K.C i).subtype_injective
  rw [order] at h
  apply lt_of_lt_of_le _ h
  exact lt_of_le_of_lt (Nat.le_succ _) ((Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_left p.property.two_le _))

theorem general_supported {m : ℕ} (z : Fin m → Cycle E p)
    (old : ∀ q ∉ ({p} ∪ S : PrimeSet), ¬ q.val ∣ (N₃) → ∀ j, UnramClass E p q (z j)) :
    Supported E p d K.fixed (ξ₃) z (S₃) (N₃) := by
  intro q hq hn
  have good : ¬MarkedData.bad E p q := fun h => hq (hb q h)
  obtain ⟨ne,hg⟩ := Harmonic.Pivot.covers_good E p good
  refine ⟨ne,hg,fun h => hn (Trial.retained_divisor p d π E S hp hG hb K x q h hq),
    fun g ħ => ?_,old q hq hn⟩
  by_contra v
  exact hn (Trial.admits_support (prior_admits p d π E S hp hG hb K x i) ⟨g,ħ,v⟩)

theorem no_classes : Supported E p d K.fixed (ξ₃) (m := 0) Fin.elim0 (S₃) (N₃) :=
  general_supported p d π E S hp hG hb K x i _ (fun _ _ _ j => Fin.elim0 j)

theorem two_classes (w : (Tilt.Record.panel p d π E S hp hG hb K).Witness i x)
    (z : Fin 2 → Cycle E p) (hz : classes E p z = w.pair) :
    Supported E p d K.fixed (ξ₃) z (S₃) (N₃) :=
  general_supported p d π E S hp hG hb K x i z (fun q hq hn =>
    Trial.old_support p d π E S hp hG hb K x i w z hz q hq
      (fun h => hn (h.trans (prior_divides p d π E S hp hG hb K x i))))

def Tests (c : ℝ → ℝ) : Prop :=
  ∀ n, Nat.card (K.C i) = p.val ^ (n+1) → ∀ t ∈ ({a₈,b₈} : Set ℝ),
    Rates E p d n (k₃) K.fixed (ξ₃) (m := 0) Fin.elim0 t (c t) ∧
    ∀ (w : (H₂).Witness i x) (z : Fin 2 → Cycle E p), classes E p z = w.pair →
      Rates E p d n (k₃) K.fixed (ξ₃) z t (c t)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.height_lt
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.general_supported
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.no_classes
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.two_classes
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.Tests
