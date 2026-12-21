import Bridge.PowerReplacementModeError

/-!
# A freely chosen center for the absolute rational prime count

Use the actual value of π(t) when centering at the base-field prime
count. The same argument works for any real center and absolute error.
The constants do not depend on the size of the label set.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top
open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef
open ECPoints.PowerLocal.Box ECPoints.PowerLocal.Replacement
attribute [local instance] isGalois_fixedField

variable {G : Type} [CommGroup G] [Fintype G] {C : Subgroup G}
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1))))
    (S : PrimeSet) (n : ℕ) (B : PrimeSet)
local notation "R" => Reading p (k+1) B

def SingleAt (hk : k ≤ n) (μ err t : ℝ) : Prop :=
  |((primes p S n t).card : ℝ) - μ / Nat.totient (p.val ^ (n+1))| ≤
    err ∧
  ∀ u : Nat.Primes → ℕ,
    |((modePrimes E p k S n B u 1 t).card : ℝ) -
      μ / Nat.totient (p.val ^ (n+1)) * quietMass E p n /
      modeSize p k n B hk u| ≤ err

def PrimeAt (D : Subgroup G) (B : PrimeSet) (n : ℕ) (μ err t : ℝ) : Prop :=
  |primeTotal G S D t - μ| ≤ err ∧
  ∀ ψ : Frequency (Reading p (k+1) B),
    ‖primeMode E p k ℓ S D B ψ t - (μ : ℂ) * widthMean (quietMass E p n) ψ‖ ≤ err

variable (H : InertiaType ℓ C n k) (hk : k ≤ n)
    (pos : ∀ v ∈ B, 0 < MarkedData.width E p v)
    {μ err t : ℝ}

include H pos in
theorem prime_at (odd : 3 ≤ p.val)
    (h : SingleAt E p k S n B hk μ err t) :
    PrimeAt E p k ℓ S C B n μ (cost p n * err) t := by
  constructor
  · rw [total_count p S n H.order H.cyclic]
    exact total_error p n h.1
  intro ψ
  by_cases hψ : ψ = 0
  · subst ψ
    have b := h.2 0
    rw [zero_primes,zero_size p k n B hk,Nat.cast_one,div_one,div_mul_eq_mul_div] at b
    rw [trivial_count E p k ℓ S n B H.order H.cyclic,widthMean,ite_eq_left rfl,
      ← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_mul,
      ← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact total_error p n b
  let σ : QB →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨u,_,_,rep⟩ := represents p k B σ ψ
  obtain ⟨d,_,hd,hd'⟩ := mode_order p k n B hk u σ ψ rep odd hψ
  have b := h.2 u
  have b' := h.2 (scaleMode p.val u)
  rw [hd] at b
  rw [hd',scale_primes] at b'
  rw [widthMean,ite_eq_right hψ,mul_zero,sub_zero,
    prime_mode E p k ℓ S n B σ ψ rep H hk pos]
  simp only [← Complex.ofReal_natCast,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact cancel_error p n d b b'

theorem single_at_iff {c K X : ℝ} :
    SingleAt E p k S n B hk (primeMain t) (K * endpointLoss c X t) t ↔
      SingleErrors E p k S n B hk c K X t := Iff.rfl

theorem prime_at_iff {c K X : ℝ} :
    PrimeAt E p k ℓ S C B n (primeMain t) (K * endpointLoss c X t) t ↔
      PrimeErrors E p k ℓ S C B n c K X t := Iff.rfl

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.prime_at
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.prime_at_iff
