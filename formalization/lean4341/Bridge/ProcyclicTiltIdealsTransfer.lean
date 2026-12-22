import Bridge.ProcyclicTiltIdealsCost

/-!
# Exact equivalence of the screened rational and ordinary prime ideal inputs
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

theorem rare_mono {A B : Query}
    (ha : rare (miss p d π E S hp hG hb A))
    (step : ∀ᶠ X : ℝ in atTop, Compare (D₀) (S₃) X A B) :
    rare (miss p d π E S hp hG hb B) := by
  have fin : ∀ X, Finite ↥(MarkedSpace G X) := fun X =>
    @Finite.of_fintype _ (Tilt.Record.sample p hp hG X)
  apply ha.weaken
  filter_upwards [step] with X main
  intro φ
  let _ := Tilt.Record.sample p hp hG X
  rintro ⟨C,δ,hg,ht,i,bad⟩
  refine ⟨C,δ,hg,ht,i,fun h => bad ?_⟩
  exact compare p d π E S hp hG hb (readKey p d π E S hp hG hb φ)
    (own p d π E S hp hG hb φ) i hg.1 main h

theorem input_iff :
    Input p d π E S hp hG hb ideals ↔ Input p d π E S hp hG hb rational := by
  constructor
  · rintro ⟨c,κ,hc,hκ,ha⟩
    refine ⟨c,((D₀) : ℝ)^2 * loss 2 (S₃) κ, hc,
      mul_nonneg (sq_nonneg _) (loss_nonneg _ _ hκ), rare_mono p d π E S hp hG hb ha ?_⟩
    filter_upwards [transfer_rate c] with X step
    intro t ht L _ _ hd P hP hx hs
    exact (step t ht (D₀) 2 (S₃) κ L hd P hP hx hs).1
  rintro ⟨c,κ,hc,hκ,ha⟩
  refine ⟨c,loss 2 (S₃) κ, hc,loss_nonneg _ _ hκ, rare_mono p d π E S hp hG hb ha ?_⟩
  filter_upwards [transfer_rate c] with X step
  intro t ht L _ _ hd P hP hx hs
  exact (step t ht (D₀) 2 (S₃) κ L hd P hP hx hs).2

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Ideals

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Ideals.rare_mono
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Ideals.input_iff
