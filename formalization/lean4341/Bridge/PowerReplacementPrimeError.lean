import Bridge.PowerReplacementModeError

/-!
# Uniform transfer from ordinary single-mode estimates

Counting a progression and one vanishing mode at a time suffices for
every complex frequency of every full projected silent pivot.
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

variable (H : InertiaType ℓ C n k) (hk : k ≤ n)
    (pos : ∀ v ∈ B, 0 < MarkedData.width E p v)
    {c K X t : ℝ} (bounds : SingleErrors E p k S n B hk c K X t)

include H bounds in
theorem zero_error :
    ‖primeMode E p k ℓ S C B 0 t - (primeMain t : ℂ) * widthMean (quietMass E p n) (0 : Frequency R)‖ ≤
      cost p n * K * endpointLoss c X t := by
  have b := bounds.2 0
  rw [zero_primes,zero_size p k n B hk,Nat.cast_one,div_one,div_mul_eq_mul_div] at b
  rw [trivial_count E p k ℓ S n B H.order H.cyclic,widthMean,ite_eq_left rfl,
    ← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_mul,
    ← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact total_error p n b

include H pos bounds in
theorem nonzero_error (odd : 3 ≤ p.val) (ψ : Frequency R) (hne : ψ ≠ 0) :
    ‖primeMode E p k ℓ S C B ψ t - (primeMain t : ℂ) * widthMean (quietMass E p n) ψ‖ ≤
      cost p n * K * endpointLoss c X t := by
  let σ : QB →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨u,_,_,rep⟩ := represents p k B σ ψ
  obtain ⟨d,_,hd,hd'⟩ := mode_order p k n B hk u σ ψ rep odd hne
  have b := bounds.2 u
  have b' := bounds.2 (scaleMode p.val u)
  rw [hd] at b
  rw [hd',scale_primes] at b'
  rw [widthMean,ite_eq_right hne,mul_zero,sub_zero,
    prime_mode E p k ℓ S n B σ ψ rep H hk pos]
  simp only [← Complex.ofReal_natCast,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [mul_assoc]
  exact cancel_error p n d b b'

include H pos in
theorem prime_errors (odd : 3 ≤ p.val)
    (h : SingleErrors E p k S n B hk c K X t) :
    PrimeErrors E p k ℓ S C B n c (cost p n * K) X t := by
  constructor
  · rw [total_count p S n H.order H.cyclic,mul_assoc]
    exact total_error p n h.1
  · intro ψ
    by_cases hψ : ψ = 0
    · subst ψ
      exact zero_error E p k ℓ S n B H hk h
    · exact nonzero_error E p k ℓ S n B H hk pos h odd ψ hψ

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.zero_error
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.nonzero_error
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.prime_errors
