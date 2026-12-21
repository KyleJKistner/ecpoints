import Bridge.ProcyclicTiltRecordPanel

/-!
# Two explicit prime-frequency tests, with no inferred or ideal history law
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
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
    {X : ℝ} (φ : ↥(MarkedSpace G X))

local notation "Q₂" => Site.selected p d π E S hp hG φ
local notation "J₂" => activeSites E p S hp hG d π φ
local notation "w₂" => Pivot.degree p d π ∘ inertiaType φ.val

local notation "L₂" => slots p d π E S hp hG hb φ

local notation "A₂" => arrange p d π E S hp hG hb φ

local notation "B₂" => retained p d π E S hp hG φ

local notation "K₂" => readKey p d π E S hp hG hb

variable [Fintype ↥(MarkedSpace G X)] (K : Key G p d)

local notation "D₂" => block p d π E S hp hG hb (X := X)

local notation "R₂" => panel p d π E S hp hG hb (X := X)

open ECPoints.Drift ECPoints.PowerLocal.Conditioning
local notation "H₂" => (R₂) K

/-- The prefix contains every field with the same initial record and
previous projected factors. Current and future factors are unexposed. -/
def prefixCell (x : ↥((D₂) K)) (i : Fin K.m) :=
  Tree.slice (H₂).disclosed i.val x

/-- The numerical obligations on one actual prefix. -/
def trial (x : ↥((D₂) K)) (i : Fin K.m) : Prop :=
  |rate (prefixCell p d π E S hp hG hb K x i) ((H₂).hit i) -
      probability p d π (K.C i)| ≤ precision p d ∧
    (2 ≤ (H₂).height i.val x → ∃ w : (H₂).Witness i x,
      rate (prefixCell p d π E S hp hG hb K x i) ((H₂).joint w) ≤
        probability p d π (K.C i) / (p.val:ℚ)^2 + precision p d)

def passes : Prop :=
  ∀ i, trial p d π E S hp hG hb ((K₂) φ) (own p d π E S hp hG hb φ) i

theorem all_tests :
    (H₂).Tests π K.C (fun y => passes p d π E S hp hG hb y.val) := by
  intro i y h
  obtain ⟨u,hu⟩ := y
  have e : (K₂) u = K := (mem_filter.mp hu).2
  subst K
  exact h i

theorem passes_prepared :
    Tree.Prepared p d π E S hp hG (K₂) (fun x => passes p d π E S hp hG hb x) φ :=
  prepared p d π E S hp hG hb φ _ (all_tests p d π E S hp hG hb _)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.prefixCell
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.trial
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.all_tests
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.passes_prepared
