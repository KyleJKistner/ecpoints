import Bridge.ProcyclicTiltEndpointScope

/-!
# Two endpoint tests on the retained history imply its exact drift hypothesis
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval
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


variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ}

variable [Fintype ↥(MarkedSpace G X)] (K : Key G p d)
local notation "D₂" => Tilt.Record.block p d π E S hp hG hb (X := X) K
local notation "H₂" => Tilt.Record.panel p d π E S hp hG hb (X := X) K

variable (x : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K))
local notation "R₃" => Tree.Ordered.schedule (H₂) x
local notation "N₃" => kwConductor (fixedField x.val.val)
local notation "r₃" => reduced S (markedCoordinates p hp hG x.val)
local notation "P₃" => Schedule.place (R₃)

open ECPoints.Drift
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot
variable (ready : BoxReady X (reduced S (markedCoordinates p hp hG x.val))) (i : Fin K.m)
local notation "A₅" => assignment p d π E S hp hG hb K
local notation "F₃" => Slot.factor p d π E S X K
local notation "e₄" => rectangle p d π E S hp hG hb K x ready
local notation "U₅" => choices p d π E S X K i
local notation "Z₅" => prefixCell p d π E S hp hG hb K x i
local notation "D₅" => OptionAt p d π E S X K
local notation "k₃" => Pivot.degree p d π (K.C i)
local notation "ξ₃" => Schedule.prior (R₃) i

local notation "a₈" => Intervals.a X (K.band i)
local notation "b₈" => Intervals.b X (K.band i)
local notation "C₈" => ((Finset.card (insert p S)) : ℝ)
local notation "θ₈" => probability p d π (K.C i)

open ECPoints.Curve.Record (Cycle classes)
variable {D c M γ : ℝ}

def Accurate (p : Nat.Primes) (d : ℕ) (S : PrimeSet) (X D c M γ : ℝ) : Prop :=
  ∀ (H J : ℝ) (n : ℕ) (Ω : Type) (s : Finset Ω) (r : Ω → Prop) (u : ℚ),
    Selected.lower X ≤ H → J = (1+(Real.log X)⁻¹ ^ 2) * H →
    (n:ℝ) ≤ (Real.log (Real.log X))^2 + (Finset.card (insert p S) : ℝ) → 0 ≤ u → u ≤ 1 →
    Estimates X H J p.val D c M γ n (d+1) s r u → |rate s r - u| ≤ precision p d

theorem eventually_accurate (hD : 0 < D) (hc : 0 < c) (hc' : c ≤ 1/2)
    (hM : 0 ≤ M) (hγ : 0 < γ) :
    ∀ᶠ X : ℝ in atTop, Accurate p d S X D c M γ :=
  accurate hD (show 1 ≤ (p.val:ℝ) by exact_mod_cast p.property.one_lt.le) hc hc' hM hγ
    (precision_pos p d) _ _

/-- Endpoint obligations refer to this specific draw's slots and old classes.
The second test is omitted when the old space has dimension below two. -/
def Checked (D c M γ : ℝ) : Prop :=
  Estimates X (a₈) (b₈) p.val D c M γ K.fixed.card (d+1) (U₅)
    (Slot.hit p d (k₃) (ξ₃)) (θ₈) ∧
    (2 ≤ (H₂).height i.val x → ∃ (w : (H₂).Witness i x) (z : Fin 2 → Cycle E p),
      classes E p z = w.pair ∧
      Estimates X (a₈) (b₈) p.val D c M γ K.fixed.card (d+1) (U₅)
        (Slot.pairHit p d E (k₃) (ξ₃) z) ((θ₈) / (p.val:ℚ)^2))

include ready in
theorem checked (acc : Accurate p d S X D c M γ)
    (ok : Checked p d π E S hp hG hb K x i D c M γ) :
    trial p d π E S hp hG hb K x i := by
  apply (Slot.trial_iff p d π E S hp hG hb K x ready i).mpr
  obtain ⟨low,eq,_⟩ := exact_interval p d π E S hp hG hb K x ready i
  have len := retained_bound p d π E S hp hG hb K x ready
  have valid := valid_probability p d π (K.C i)
  refine ⟨acc _ _ _ _ _ _ _ low eq len valid.1.le valid.2 ok.1,fun big => ?_⟩
  obtain ⟨w,z,hz,test⟩ := ok.2 big
  refine ⟨w,z,hz,?_⟩
  have hb₂ : 1 ≤ (p.val:ℚ)^2 := one_le_pow₀ (by exact_mod_cast p.property.one_lt.le)
  have h₀ : 0 ≤ (θ₈) / (p.val:ℚ)^2 := div_nonneg valid.1.le (sq_nonneg _)
  have h₁ : (θ₈) / (p.val:ℚ)^2 ≤ 1 :=
    (div_le_self valid.1.le hb₂).trans valid.2
  have le := (abs_le.mp (acc _ _ _ _ _ _ _ low eq len h₀ h₁ test)).2
  exact (sub_le_iff_le_add'.mp le)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.Accurate
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.eventually_accurate
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.Checked
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.checked
