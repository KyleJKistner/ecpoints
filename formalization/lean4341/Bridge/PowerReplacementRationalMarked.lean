import Bridge.PowerReplacementRationalRates
import Bridge.ProcyclicTiltFourierEstimate

/-!
# Passing only the tested powers to marked Fourier inversion

This specializes the reduction of ProcyclicTiltFourierError and
ProcyclicTiltFourierEstimate to exactly the two exponents contributing
to the integral Fourier balance and the prescribed boolean test.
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


local notation "Rates₀" => Pairs.EventRates E p d n (j+1) T ξ z test t err

include lc hd hj in
theorem events_of_rational (rates : RationalRates E p d j n T ξ z t err) :
    Rates₀ := by
  intro v _ _ _ _ a _
  let F := Record.Mode.field p (j+1) T v (exposure E p (level p n) z ξ)
  exact rates v _
    (Modes.liftEvent_stable (AlgEquiv.restrictNormalHom F (K₁ := QB) (F := ℚ))
      (AlgEquiv.restrictNormalHom_surjective QB) _
      (Modes.event_stable E p d n (j+1) T v ξ z (h₀) a test))
    (Modes.generators E p d n (j+1) T v ξ z lc a test (Nat.succ_le_succ hd))

local notation "M₁" => fun v => Record.Mode.field p (j+1) T v (exposure E p (level p n) z ξ)

/-- A different quotient may be used for an exponent, provided it
recognizes exactly the same splitting condition. -/
def Covered (err : ℝ) : Prop :=
  ∀ u : Nat.Primes → ℕ, (∀ q, u q < p.val^(j+1)) → (∀ q ∉ T, u q = 0) →
    ∀ e : ℕ, e = 1 ∨ e = p.val → ∃ v : Nat.Primes → ℕ, ∃ a : ℕ,
      (∀ g, Record.Mode.value p (j+1) T u g ^ e = 1 ↔
        Record.Mode.value p (j+1) T v g ^ a = 1) ∧
      ∀ [NumberField ((M₁) v)] [IsGalois ℚ ((M₁) v)],
        PrimeError ((M₁) v) (Modes.liftEvent (AlgEquiv.restrictNormalHom
          ((M₁) v) (K₁ := QB) (F := ℚ)) (Modes.event E p d n (j+1) T v ξ z a test)) t err

local notation "Given₀" => Covered E p d j n T ξ z test t err

theorem cover_events (rates : Rates₀) : Given₀ :=
  fun _ h₁ h₂ _ h₃ => ⟨_,_,fun _ => Iff.rfl,@fun _ _ => rates _ h₁ h₂ _ h₃⟩

include lc hj rep clean ht in
theorem covered_error (rates : Given₀)
    (bound : ∀ q, u q < p.val^(j+1)) (support : ∀ q ∉ T, u q = 0)
    (he : e = 1 ∨ e = p.val) :
    |(P₁) e - (primeMass t / (A₁)) * (m₁) e| ≤ err + S.card := by
  obtain ⟨v,a,same,rate⟩ := rates u bound support e he
  let _ := Modes.number E p d n (j+1) T v ξ z lc
  let _ := Modes.galois E p d n (j+1) T v ξ z lc (h₀)
  let _ : Normal ℚ ((M₁) v) := (Modes.galois E p d n (j+1) T v ξ z lc (h₀)).2
  have hr := @rate inferInstance inferInstance
  unfold PrimeError at hr
  rw [Modes.event_mass E p d n (j+1) T v ξ z lc (h₀) a test ((k₁) e)
    (fun g => (transfer p d j n T ι hj ψ σ rep e g).trans (same g.val))] at hr
  have h := deleted_error S _ _ hr
  have eq : (H₁) e = atMode E p d j n T ξ z test S t v a := by
    ext q
    simp only [atMode,Finset.mem_filter,same]
  rw [← actual E p d j n T ξ z test S t v a lc clean ht,← eq] at h
  refine Eq.trans_le ?_ h
  unfold portionOf scale modelCount
  simp only [div_eq_mul_inv,mul_inv]
  ring_nf

include lc hj rep clean ht in
theorem integral_error (rates : Rates₀)
    (bound : ∀ q, u q < p.val^(j+1)) (support : ∀ q ∉ T, u q = 0)
    (he : e = 1 ∨ e = p.val) :
    |(P₁) e - (primeMass t / (A₁)) * (m₁) e| ≤ err + S.card :=
  covered_error E p d j n T ι hj ξ z test ψ S t u e lc clean σ rep ht
    (cover_events E p d j n T ξ z test t rates) bound support he

theorem integral_balance (f g : ℕ → ℝ) (c : ℝ)
    (h : ∀ a, a = 1 ∨ a = p.val → |f a - c * g a| ≤ err) :
    ‖(balance p n f : ℂ) - (c : ℂ) * (balance p n g : ℂ)‖ ≤
      (((p.val ^ (n+1) + p.val ^ n : ℕ) : ℝ)) * err := by
  let a (x : ℕ) := if x = 1 then 1 else p.val
  have e (F : ℕ → ℝ) : balance p n F = balance p n (F ∘ a) := by
    simp [balance,a,p.property.ne_one]
  rw [e f,e g]
  exact balance_error _ _ _ _ _ fun i => h (a i) (by unfold a; split <;> simp)

include inj H hj lc clean ht in
theorem covered_marked (rates : Given₀) (v : Reading p (d+1) T) :
    |Fourier.count (Z₁) (tameReading p d π T) v -
        primeMass t * predicted E p d j n T ι hj ξ z test v| ≤
       ((p.val ^ (n+1) + p.val ^ n : ℕ) : ℝ) * (err + S.card) := by
  rw [predicted,← mul_div_assoc,← div_mul_eq_mul_div]
  apply comparison
  intro ψ
  let σ : QB →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨u,hu,hs,rep⟩ := represents p j T σ (pull p d j T ι ψ)
  rw [prime_transform E p d j n π T ι inj H hj ξ z test ψ S t u clean σ rep,model_transform]
  apply integral_balance
  exact fun a => covered_error E p d j n T ι hj ξ z test ψ S t u a lc clean σ rep ht rates hu hs

include inj H hj lc clean ht in
theorem events_marked (rates : Rates₀) (v : Reading p (d+1) T) :
    |Fourier.count (Z₁) (tameReading p d π T) v -
        primeMass t * predicted E p d j n T ι hj ξ z test v| ≤
       ((p.val ^ (n+1) + p.val ^ n : ℕ) : ℝ) * (err + S.card) :=
  covered_marked E p d j n π T ι inj H hj ξ z test S t lc clean ht
    (cover_events E p d j n T ξ z test t rates) v

include inj H hj hd lc clean ht in
theorem marked_of_two (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    {ε : ℝ} (h : Pairs.TwoIdeals E p d n (j+1) T ξ z lc (h₀)
      (Nat.succ_le_succ hd) test hp hi t ε) (v : Reading p (d+1) T) :
    |Fourier.count (Z₁) (tameReading p d π T) v -
        primeMass t * predicted E p d j n T ι hj ξ z test v| ≤
       ((p.val ^ (n+1) + p.val ^ n : ℕ) : ℝ) *
        (2 * Pairs.cost p m test * (ε + (Real.sqrt t + S.card)) + S.card) :=
  events_marked E p d j n π T ι inj H hj ξ z test S t lc clean ht
    (Pairs.clean_rates E p d n (j+1) T ξ z lc (h₀) (Nat.succ_le_succ hd)
      test hp hi S clean ht h) v

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.events_of_rational
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.Covered
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.cover_events
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.covered_error
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.integral_error
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.integral_balance
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.covered_marked
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.events_marked
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.marked_of_two
