import Bridge.ProcyclicTiltApplyClosed
import Bridge.PowerReplacementRationalScale

/-!
# The ideal and rational endpoints on the actual width-one schedule
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Ideals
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

open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier
local notation "D₁" => ((Fourier.size p d (Nat.card G)) : ℝ)
local notation "θ₁" => probability p d π (Key.C K i)

open ECPoints.Exclusion.PrimeIdeals ECPoints.Curve.Record
open Module NumberField
open ECPoints.Conductor.Primitive ECPoints.Global.RelativeVariety ECPoints.PowerLocal.Conditioning
local notation "D₀" => Modes.degreeCap E p d (Nat.card G)

abbrev Query := (L : IntermediateField ℚ QB) → [NumberField L] → [IsGalois ℚ L] → ℝ → Prop

def ideals (c K : ℝ) : Query :=
  fun L _ _ t => CyclicIdeals L t (K * rate c t)

def rational (c K : ℝ) : Query :=
  fun L _ _ t => RationalError L t (K * rate c t)

def modes (R : Query) (n j : ℕ) {m : ℕ} (z : Fin m → Cycle E p) (t : ℝ) : Prop :=
  ∀ u : Nat.Primes → ℕ,
  ∀ [NumberField (Mode.field p (j+1) K.fixed u (exposure E p (ECPoints.Curve.Record.level p n) z (ξ₃)))]
    [IsGalois ℚ (Mode.field p (j+1) K.fixed u (exposure E p (ECPoints.Curve.Record.level p n) z (ξ₃)))],
    R (Mode.field p (j+1) K.fixed u (exposure E p (ECPoints.Curve.Record.level p n) z (ξ₃))) t

def tests (R : Query) : Prop :=
  ∀ n, Nat.card (K.C i) = p.val ^ (n+1) → ∀ j, (k₃) = j+1 →
    ∀ t ∈ ({a₈,b₈} : Set ℝ),
      modes p d π E S hp hG hb K x i R n j (m := 0) Fin.elim0 t ∧
      ∀ (w : (H₂).Witness i x) (z : Fin 2 → Cycle E p), classes E p z = w.pair →
        modes p d π E S hp hG hb K x i R n j z t

theorem rational_tests (c κ : ℝ) :
    tests p d π E S hp hG hb K x i (rational c κ) ↔
      Application.Candidate p d π E S hp hG hb K x i (fun t => κ * rate c t) := Iff.rfl

/-- An input is needed only if the original draw passes the geometric cuts.
A single failure event covers all possible prefix records and both endpoints. -/
def miss (R : Query) (X : ℝ) (φ : ↥(MarkedSpace G X)) : Prop :=
  let _ := Tilt.Record.sample p hp hG X
  ∃ (C : Subgroup G) (δ : ℝ), GoodSample E p S hp hG d π δ C X φ ∧
    Thin.all_occupied X (reduced S (markedCoordinates p hp hG φ)) ∧
    ∃ i, ¬tests p d π E S hp hG hb (readKey p d π E S hp hG hb φ)
      (own p d π E S hp hG hb φ) i R

def Input (model : ℝ → ℝ → Query) : Prop :=
  ∃ c κ, 0 < c ∧ 0 ≤ κ ∧ rare (miss p d π E S hp hG hb (model c κ))

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Ideals

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Ideals.rational_tests
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Ideals.miss
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Ideals.Input
