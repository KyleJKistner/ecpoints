import Bridge.ProcyclicTiltFourierImage
import Bridge.ProcyclicTiltModeUniform

/-!
# Both integral Fourier terms on actual width-one prime marks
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

def splitPrimes : PrimeSet := (primes p S n t).filter (fun q =>
  MarkedData.width E p q = 1 ∧ Modes.gate E p d (j+1) ξ z test (Harmonic.Frob q))

local notation "q₀" => splitPrimes E p d j n ξ z test S t

def markedPairs (C : Subgroup G) : Finset (Nat.Primes × G) :=
  (q₀) ×ˢ generators C

def atMode : PrimeSet :=
  (q₀).filter (fun q => Record.Mode.value p (j+1) T u (Harmonic.Frob q) ^ e = 1)

def Clean : Prop :=
  ∀ q ∉ S, q ≠ p ∧ Ramification.Good E q ∧ q ∉ T ∧
    (∀ g ∈ inertia q, ξ (loc q g) = 1) ∧ ∀ i, Record.UnramClass E p q (z i)

local notation "Z₁" => markedPairs E p d j n ξ z test S t C
local notation "H₁" => atMode E p d j n T ξ z test S t u
local notation "P₁" => fun l => ((Finset.card ((H₁) l)) : ℝ)

variable (clean : Clean E p d T ξ z S)
    (σ : QB →ₐ[ℚ] ℂ) (rep : Represents p j T σ (pull p d j T ι ψ) u)

include inj H hj clean rep in
theorem prime_transform :
    transform (Z₁) (tameReading p d π T) ψ = (balance p n (P₁) : ℂ) := by
  rw [transform,markedPairs,Finset.sum_product]
  refine Eq.trans (b := ∑ q ∈ (q₀), terms p n (fun e =>
    Record.Mode.value p (j+1) T u (Harmonic.Frob q) ^ e = 1)) ?_
    (sum_terms p n (q₀) (fun e q =>
      Record.Mode.value p (j+1) T u (Harmonic.Frob q) ^ e = 1))
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨_,away,div⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
  exact prime_identity p d j n π T ι inj H hj ψ div σ rep (clean q away).2.2.1

include clean lc in
theorem actual [Normal ℚ (Record.Mode.field p (j+1) T u (exposure E p (level p n) z ξ))]
    [NumberField (Record.Mode.field p (j+1) T u (exposure E p (level p n) z ξ))]
    [IsGalois ℚ (Record.Mode.field p (j+1) T u (exposure E p (level p n) z ξ))]
    (ht : 0 ≤ t) :
    (H₁) e = frobeniusBelow (F₀) (O₀) t \ S := by
  ext q
  rw [atMode,splitPrimes,mem_filter,mem_filter,mem_primes _ _ _ ht,
    Finset.mem_sdiff,mem_frobeniusBelow _ _ q ht]
  by_cases hs : q ∈ S
  · simp only [hs,not_true_eq_false,false_and,and_false]
  obtain ⟨ne,good,away,hf,hu⟩ := clean q hs
  have hun := Modes.unram E p d n (j+1) T u ξ z lc ne good away hf hu
  change _ ↔ ((_ ∧ _ ∧ (O₀) ((r₀) (Harmonic.Frob q))) ∧ _)
  have hfrob : level p n (Harmonic.Frob q) = 1 ↔ p.val^(n+1) ∣ q.val - 1 :=
    level_frob p n ne
  rw [Modes.absolute E p d n (j+1) T u ξ z lc,Modes.event,hfrob]
  constructor
  · rintro ⟨⟨⟨lt,_,hd⟩,hw⟩,hm⟩
    exact ⟨⟨lt,hun,⟨hd,hm⟩,hw⟩,hs⟩
  · rintro ⟨⟨lt,_,⟨hd,hm⟩,hw⟩,_⟩
    exact ⟨⟨⟨lt,hs,hd⟩,hw⟩,hm⟩

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.prime_transform
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.actual
