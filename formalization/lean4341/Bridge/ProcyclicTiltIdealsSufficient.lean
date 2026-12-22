import Bridge.ProcyclicTiltIdealsTransfer

/-!
# Ordinary ideal counts suffice for the entire width-one row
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

open ECPoints.Conductor.Primitive ECPoints.Global.RelativeVariety ECPoints.PowerLocal.Conditioning
local notation "D₁" => ((Fourier.size p d (Nat.card G)) : ℝ)
local notation "S₃" => (singleton p ∪ S : PrimeSet)

open ECPoints.Exclusion.PrimeIdeals ECPoints.Curve.Record
open Module NumberField
local notation "D₀" => Modes.degreeCap E p d (Nat.card G)

variable (hi : (residual E p).IsIrreducible)

include hi in
theorem sufficient (h : Input p d π E S hp hG hb ideals) :
    Application.Closed p d π E S hp hG hb := by
  obtain ⟨c,κ,hc,hκ,ha⟩ := (input_iff p d π E S hp hG hb).mp h
  obtain ⟨b,M,hb₀,hb₁,hM,ev⟩ := Application.cost (S₃) (Nat.card G) c hc κ hκ
  refine ⟨b,M,hb₀,hb₁,hM,?_⟩
  intro C δ
  have fin : ∀ X, Finite ↥(MarkedSpace G X) := fun X =>
    @Finite.of_fintype _ (Tilt.Record.sample p hp hG X)
  apply ha.weaken
  filter_upwards [ev] with X num
  intro φ
  let _ := Tilt.Record.sample p hp hG X
  rintro ⟨good,ht,i,bad⟩
  refine ⟨C,δ,good,ht,i,fun h => bad ?_⟩
  let K := readKey p d π E S hp hG hb φ
  let x := own p d π E S hp hG hb φ
  exact Application.plain p d π E S hp hG hb K x i hi good
    (err := fun t => κ * rate c t) num ((rational_tests p d π E S hp hG hb K x i c κ).mp h)

theorem of_law [Nontrivial G] {D : ℕ} (cap : Modes.degreeCap E p d (Nat.card G) ≤ D)
    (W : RationalLaw D) : Input p d π E S hp hG hb ideals := by
  apply (input_iff p d π E S hp hG hb).mpr
  refine ⟨W.c,D,W.c_pos,Nat.cast_nonneg _,?_⟩
  let F := W.family (S₃) ((Modes.two_le E p d (Nat.card G)).trans cap)
  have ha := Application.diagonal p hp hG F Limits.threshold Limits.threshold_top
  have fin : ∀ X, Finite ↥(MarkedSpace G X) := fun X =>
    @Finite.of_fintype _ (Tilt.Record.sample p hp hG X)
  apply ha.weaken
  filter_upwards [Modes.screened p d π E S hp hG hb cap W] with X pass
  intro φ
  let _ := Tilt.Record.sample p hp hG X
  rintro ⟨C,δ,good,_,i,bad⟩
  by_contra safe
  let K := readKey p d π E S hp hG hb φ
  let x := own p d π E S hp hG hb φ
  have checked := pass K x good.1 safe i
  exact bad ((rational_tests p d π E S hp hG hb K x i W.c D).mpr
    (Application.candidate p d π E S hp hG hb K x i checked))

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Ideals

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Ideals.sufficient
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Ideals.of_law
