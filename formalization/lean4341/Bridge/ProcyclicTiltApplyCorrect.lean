import Bridge.ProcyclicTiltApplyMatch
import Bridge.ProcyclicTiltApplyCost

/-!
# Every exact cumulative count is close to the corresponding model mass
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application
open Filter Finset
open scoped Topology Classical



open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier
open ECPoints.Exclusion ECPoints.PowerLocal.Conditioning
open ECPoints.Curve.Record (Cycle UnramClass classes)
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000


variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (K : Key G p d) (i : Fin K.m) (j n : ℕ)
    (H : InertiaType π (K.C i) n j)
    (ξ : GQ →* Sampling.Cyclic p (d+1)) {m : ℕ} (z : Fin m → Cycle E p)
    (test : Bool) (r : Nat.Primes × G → Prop)
    (rule : ∀ q g, r (q,g) ↔ Modes.gate E p d (j+1) ξ z test (Harmonic.Frob q))
    (S' : PrimeSet) (le : ({p} ∪ S : PrimeSet) ⊆ S') (t : ℝ)
local notation "α₀" => Key.labels K i
local notation "J₀" => Key.C K i
local notation "S₀" => (singleton p ∪ S : PrimeSet)
local notation "Y₁" => markedPairs E p d j n ξ z test S' t (Key.C K i)
local notation "f₁" => tameReading p d π (Key.fixed K)
local notation "q₁" => Interval.below p d π E S K i r t
local notation "N₁" => Interval.cumulative p d π E S K i r t

variable (hj : j ≤ n) (hd : j ≤ d)
    (ι : Sampling.Cyclic p (j+1) →* Sampling.Cyclic p (d+1)) (inj : Function.Injective ι)
    (lc : IsLocallyConstant ξ) {X c M : ℝ} {P : ℕ} {err : ℝ → ℝ}
    (pos : 0 < P) (cap : (P : ℝ) ≤ X^2) (aff : Affordable ({p} ∪ S) (Nat.card G) c M X err)
    (sup : Modes.Supported E p d K.fixed ξ z ({p} ∪ S) P)
local notation "β₀" => predicted E p d j n (Key.fixed K) ι hj ξ z
local notation "Z₀" => omitSet (S₀) P
local notation "A₁" => (Nat.card G : ℝ)
local notation "L₁" => TrialBudget.charge (S₀) * Real.log X

include H in
theorem order_le : p.val^(n+1) ≤ Nat.card G := by
  have h := Nat.card_le_card_of_injective _ (K.C i).subtype_injective
  exact H.order ▸ h

include H rule hd inj lc pos cap aff sup in
theorem cumulative_error (ht : Selected.lower X ≤ t)
    (rates : RationalRates E p d j n K.fixed ξ z t (err t)) :
    |(N₁) - primeMass t * ((β₀) test (α₀))| ≤ M * Thin.allowance c X t := by
  have ht' : 0 ≤ t := (Real.exp_pos _).le.trans ht
  have he := trim p d π E S K i j n H ξ z test r rule (Z₀) Finset.subset_union_left t ht'
  have hm := marked_error E p d j n π K.fixed ι inj H hj ξ z test (Z₀) t lc
    (clean (S₀) P pos sup) ht' hd rates (α₀)
  have hb := order_le p d π K i j n H
  have ha : ((p.val ^ (n+1) + p.val ^ n : ℕ) : ℝ) ≤ (A₁) + (A₁) := by
    exact_mod_cast Nat.add_le_add hb ((Nat.pow_le_pow_right p.property.pos (Nat.le_succ n)).trans hb)
  have hx := omitted (S₀) P aff.1 pos cap
  obtain ⟨herr,good⟩ := aff.2 t ht
  refine (abs_sub_le _ _ _).trans ((add_le_add he hm).trans (le_trans ?_ good))
  exact add_le_add (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _))
    (mul_le_mul ha (add_le_add le_rfl hx) (add_nonneg herr (Nat.cast_nonneg _)) (by positivity))

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.order_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.cumulative_error
