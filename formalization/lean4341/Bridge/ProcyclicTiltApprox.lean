import Bridge.ProcyclicTiltEndpoint

/-!
# Finite data on the original sample sufficient for a geometric tail

Losses include the row bill, missing mass, original bad records and
discarded histories. The scalar certificate is paid separately.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ)
    (π : G →* Sampling.Cyclic p (d+1))

local notation "M" => Sampling.Cyclic p (d+1)

open ECPoints.Conductor ECPoints.Statement ECPoints.Global.NorthBridge
open ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North Module
attribute [local instance] isGalois_fixedField

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet) (T : Set Nat.Primes)
   (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

open ECPoints.Drift ECPoints.Resample ECPoints.PowerLocal.Conditioning

theorem rate_to_prob {B : Type} [Fintype B] (P : B → Prop) :
    prob P = (rate univ P : ℝ) := by
  simp only [prob,rate,ECPoints.Drift.mass,Nat.card_eq_fintype_card,
    Fintype.card_subtype,card_univ,Rat.cast_div,Rat.cast_natCast]

variable (F : Margin.Mark G → ℝ) (X B ε : ℝ)

structure Comparison where
  [finite : Fintype ↥(MarkedSpace G X)]
  C : Type
  D : Type
  [indices : Fintype D]
  L : D → Type
  [labels : ∀ i, Fintype (L i)]
  [inhabited : ∀ i, Nonempty (L i)]
  record : ↥(MarkedSpace G X) → C
  r : ∀ i, Fibre (L i)
  b : D → ℚ
  e : Before r → ↥(MarkedSpace G X)
  R : ↥(MarkedSpace G X) → Prop
  good : ↥(MarkedSpace G X) → Prop
  P : ∀ i, FixedRow p d π (L i)
  pos : ∀ i, 0 ≤ b i
  fits : Fits (old r) e (fun _ => 1 / Fintype.card ↥(MarkedSpace G X))
  history : Histories p d π E S hp F record r (e := e) R good P
  envelope : ((∑ i, b i : ℚ) : ℝ) ≤ B
  loss : ((rate univ R + (1 - ∑ x, old r x) + ECPoints.Resample.bill r b +
    rate univ (fun y => ¬ good y) : ℚ) : ℝ) < ε

attribute [instance] Comparison.indices Comparison.labels Comparison.inhabited

#check Comparison
include hG in
theorem Comparison.tail (A : Comparison p d π E S hp F X B ε) (sur : Function.Surjective π)
    (n : ℕ) :
    prob (fun y : ↥(MarkedSpace G X) => n ≤ markedRank p d π E y) <
      B * (8/(3/2)^n) + prob (rejected p d π E S F (X := X)) + ε := by
  let _ := A.finite
  have h := marked_tail p d π E S hp hG F A.record A.r A.b A.R A.good A.P sur
    A.pos A.fits A.history n
  have hn := (Rat.cast_le (K := ℝ)).mpr h
  have hl := A.loss
  rw [rate_to_prob,rate_to_prob]
  unfold base at hn
  push_cast only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,
    Rat.cast_ofNat] at hn hl
  have hm := mul_le_mul_of_nonneg_right A.envelope
    (show (0:ℝ) ≤ 8 / (3/2)^n by positivity)
  linarith only [hn,hl,hm]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.rate_to_prob
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Comparison.tail
