import Bridge.ProcyclicTiltIdealsTests

/-!
# Only the prefix support of a single marked field is charged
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

/-- A comparison that is valid on supported fields of the bounded degree,
at just one endpoint above the lower cut. -/
def Compare (D : ℕ) (S : PrimeSet) (X : ℝ) (A B : Query) : Prop :=
  ∀ t ≥ Selected.lower X, ∀ L : IntermediateField ℚ QB, ∀ [NumberField L] [IsGalois ℚ L],
    finrank ℚ L ≤ D → ∀ P : ℕ, 0 < P → (P : ℝ) ≤ X^2 →
    Discriminant.radical S L ∣ P → A L t → B L t

variable (ready : BoxReady X (reduced S (markedCoordinates p hp hG x.val)))
    {A B : Query} (main : Compare (Modes.degreeCap E p d (Nat.card G)) ({p} ∪ S) X A B)
    {n j : ℕ} (hn : Nat.card (K.C i) = p.val ^ (n+1)) (hj : PowerLocal.Pivot.degree p d π (K.C i) = j+1)

include ready main hn hj in
theorem transport {m : ℕ} (z : Fin m → Cycle E p) (hm : m ≤ 2)
    (sup : Modes.Supported E p d K.fixed (ξ₃) z (S₃) (N₃))
    {t : ℝ} (ht : t ∈ ({a₈,b₈} : Set ℝ))
    (ha : modes p d π E S hp hG hb K x i A n j z t) :
    modes p d π E S hp hG hb K x i B n j z t := by
  have hx : ((N₃) : ℝ) ≤ X^2 :=
    le_trans (show ((N₃) : ℝ) ≤ X from x.val.property) (by nlinarith [ready.large])
  have h₁ := PowerLocal.Pivot.degree_le_height p d π (K.C i) hn
  have h₂ := (PowerLocal.Pivot.degree_spec p d π (K.C i)).1
  rw [hj] at h₁ h₂
  have lc := ((R₃).prior_lc i)
  have low := Application.low p d π E S hp hG hb K x i ready ht
  have hn' := Modes.height_lt p d K i hn
  intro u _ _
  have hD := Modes.degree E p d n (j+1) K.fixed u (ξ₃) z lc h₁ hn' hm h₂
  exact main t low _ hD (N₃) (prior_admits p d π E S hp hG hb K x i).1 hx
    (Modes.support E p d n (j+1) K.fixed u (ξ₃) z lc h₁ hn' hm h₂ le_rfl sup le_rfl).1 (ha u)

include ready main in
theorem compare (ha : tests p d π E S hp hG hb K x i A) :
    tests p d π E S hp hG hb K x i B := by
  intro n hn j hj t ht
  have h := ha n hn j hj t ht
  exact ⟨transport p d π E S hp hG hb K x i ready main hn hj (m := 0) Fin.elim0
      (by decide) (Modes.no_classes p d π E S hp hG hb K x i) ht h.1,
    fun w z hz => transport p d π E S hp hG hb K x i ready main hn hj z le_rfl
      (Modes.two_classes p d π E S hp hG hb K x i w z hz) ht (h.2 w z hz)⟩

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Ideals

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Ideals.transport
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Ideals.compare
