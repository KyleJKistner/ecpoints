import Bridge.ProcyclicTiltFourierPrimes
import Bridge.ProcyclicTiltModePowers

/-!
# An ordinary prime-count error per integral term of every projected mode
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier
open Filter Finset
open scoped Topology Classical



open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.PowerLocal.Box ECPoints.PowerLocal.Replacement
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 190000

open ECPoints.Curve.Record (Cycle BaseGal level)
open ECPoints.Curve.Record.Kummer (pair labels)
variable (E : WeierstrassCurve ℚ) [E.IsElliptic]
variable {G : Type} [CommGroup G] [Fintype G] (p : Nat.Primes)
    (d j n : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    {C : Subgroup G} (T : PrimeSet)
    (ι : Sampling.Cyclic p (j+1) →* Sampling.Cyclic p (d+1))
    (inj : Function.Injective ι)
    (H : InertiaType π C n j) (hj : j ≤ n)
local notation "V" => Reading p (j+1) T
local notation "U" => Reading p (d+1) T

local notation "W" => Sampling.Cyclic p (n+1)
local notation "N" => p.val ^ (n+1)
local notation "D" => push p d j T ι

variable (ξ : GQ →* Sampling.Cyclic p (d+1)) {m : ℕ} (z : Fin m → Cycle E p)
    (test : Bool) (ψ : Frequency (Reading p (d+1) T))
local notation "h₀" => Nat.succ_le_succ hj
local notation "D₀" => Data E p n ξ (j+1) (h₀) T z
local notation "R₀" => reads E p n ξ (j+1) (h₀) T z
local notation "V₀" => Modes.reading E p d n (j+1) T ξ z (h₀)
local notation "C₀" => Modes.checked E p d n (j+1) T ξ z (h₀) test
local notation "k₁" => Fourier.kernel p d j T ι ψ
local notation "M₀" => mark p d j n T ι
local notation "B₀" => ((Nat.card (D₀) : ℝ) * (Nat.card (ZMod (p.val ^ (n+1)))ˣ : ℝ))

variable (S : PrimeSet) (t : ℝ) (u : Nat.Primes → ℕ) (e : ℕ)
    (lc : IsLocallyConstant ξ)
local notation "P₀" => Modes.event E p d n (j+1) T u ξ z e test
local notation "F₀" => Record.Mode.field p (j+1) T u (exposure E p (level p n) z ξ)
local notation "r₀" => (AlgEquiv.restrictNormalHom (F₀) (K₁ := QB) (F := ℚ))
local notation "O₀" => Modes.liftEvent (r₀) (P₀)
local notation "Y₁" => modelPairs E p d j n T hj ξ z test
local notation "f₁" => modelLabel E p d j n T ι hj ξ z
local notation "m₁" => modelCount E p d j n T ι hj ξ z test ψ

local notation "Z₁" => markedPairs E p d j n ξ z test S t C
local notation "H₁" => atMode E p d j n T ξ z test S t u
local notation "P₁" => fun l => ((Finset.card ((H₁) l)) : ℝ)
local notation "A₁" => scale E p d j n T hj ξ z

variable (clean : Clean E p d T ξ z S)
    (σ : QB →ₐ[ℚ] ℂ) (rep : Represents p j T σ (pull p d j T ι ψ) u)
    {err : ℝ} (ht : 0 ≤ t) (hd : j ≤ d)

/-- Rational class estimates suffice. The second symmetry allows the use
of ideal counts if that route is preferred. -/
def RationalRates (err : ℝ) : Prop :=
  ∀ u : Nat.Primes → ℕ,
  ∀ [NumberField (Record.Mode.field p (j+1) T u (exposure E p (level p n) z ξ))]
    [IsGalois ℚ (Record.Mode.field p (j+1) T u (exposure E p (level p n) z ξ))],
    ∀ R : Gal((Record.Mode.field p (j+1) T u (exposure E p (level p n) z ξ))/ℚ) → Prop,
      Stable R → (∀ x y, Subgroup.zpowers x = Subgroup.zpowers y → (R x ↔ R y)) →
      PrimeError (Record.Mode.field p (j+1) T u (exposure E p (level p n) z ξ)) R t err

theorem rational_of_rates (h : Modes.Rates E p d n (j+1) T ξ z t err) :
    RationalRates E p d j n T ξ z t err :=
  fun u _ _ R hr _ => h u R hr

variable (rates : RationalRates E p d j n T ξ z t err)

include lc hj hd rep clean ht rates in
theorem mode_error :
    |(P₁) e - (primeMass t / (A₁)) * (m₁) e| ≤ err + S.card := by
  let _ := Modes.number E p d n (j+1) T u ξ z lc
  let _ := Modes.galois E p d n (j+1) T u ξ z lc (h₀)
  let _ : Normal ℚ (F₀) := (Modes.galois E p d n (j+1) T u ξ z lc (h₀)).2
  have hr := rates u (O₀)
    (Modes.liftEvent_stable (r₀) (AlgEquiv.restrictNormalHom_surjective QB)
      (P₀) (Modes.event_stable E p d n (j+1) T u ξ z (h₀) e test))
    (Modes.generators E p d n (j+1) T u ξ z lc e test (Nat.succ_le_succ hd))
  unfold PrimeError at hr
  rw [Modes.event_mass E p d n (j+1) T u ξ z lc (h₀) e test ((k₁) e)
    (transfer p d j n T ι hj ψ σ rep e)] at hr
  have h := deleted_error S _ _ hr
  rw [← actual E p d j n T ξ z test S t u e lc clean ht] at h
  have he : primeMass t * (portionOf (fun x : D₀ => (C₀) x ∧ (k₁) e ((V₀) x)) /
      (Nat.card (ZMod (p.val^(n+1)))ˣ : ℝ)) = primeMass t / (A₁) * (m₁) e := by
    unfold portionOf scale modelCount
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rwa [he] at h

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.rational_of_rates
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.mode_error
