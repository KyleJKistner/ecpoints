import Bridge.PowerReplacementRationalRay
import Bridge.PowerReplacementRationalMarked

/-!
# One pair of ordinary fields per cyclic subgroup of the label space

The power-p Fourier term can be computed on a different mode field.
The exponent vector itself is multiplied by p before its cyclic subgroup
is taken. Thus both integral terms use the same finite test list.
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



open ECPoints.Exclusion.PrimeIdeals
variable (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
local notation "F₁" => fun v => Record.Mode.field p (j+1) T v (exposure E p (level p n) z ξ)

def DirectionIdeals (ε : ℝ) : Prop :=
  ∀ c : Ray.Directions p j T, let v := Ray.exps p j T c
    ∀ [NumberField ((F₁) v)] [IsGalois ℚ ((F₁) v)], PairIdeals ((F₁) v)
      (Pairs.trial E p d n (j+1) T v ξ z lc (h₀) (Nat.succ_le_succ hd) 1 test hp hi) t ε

include hj hd lc clean ht in
theorem covered_of_directions {ε : ℝ}
    (ideals : DirectionIdeals E p d j n T hj ξ z test t lc hd hp hi ε) :
    Covered E p d j n T ξ z test t
      (2 * Pairs.cost p m test * (ε + (Real.sqrt t + S.card))) := by
  intro u _ _ a _
  obtain ⟨c,hc⟩ := Ray.select p j T u a
  let v := Ray.exps p j T c
  refine ⟨v,1,fun g => (hc g).trans (by rw [pow_one]),?_⟩
  intro _ _
  have hs : Discriminant.radical S ((F₁) v) ∣ 1 := by
    apply Discriminant.radical_dvd
    intro q hq _
    obtain ⟨hne,good,away,hf,hu⟩ := clean q hq
    exact Modes.unram E p d n (j+1) T v ξ z lc hne good away hf hu
  have he := Pairs.trial_error E p d n (j+1) T v ξ z lc (h₀) (Nat.succ_le_succ hd)
    1 test hp hi S Nat.one_pos (X := 1) (by norm_num) hs ht (ideals c)
  rwa [Real.log_one,zero_div,add_zero] at he

include inj H hj hd lc clean ht in
theorem marked_of_directions {ε : ℝ}
    (ideals : DirectionIdeals E p d j n T hj ξ z test t lc hd hp hi ε)
    (v : Reading p (d+1) T) :
    |Fourier.count (Z₁) (tameReading p d π T) v -
        primeMass t * predicted E p d j n T ι hj ξ z test v| ≤
       ((p.val ^ (n+1) + p.val ^ n : ℕ) : ℝ) *
        (2 * Pairs.cost p m test * (ε + (Real.sqrt t + S.card)) + S.card) :=
  covered_marked E p d j n π T ι inj H hj ξ z test S t lc clean ht
    (covered_of_directions E p d j n T hj ξ z test S t lc clean ht hd hp hi ideals) v

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.DirectionIdeals
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.covered_of_directions
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.marked_of_directions
