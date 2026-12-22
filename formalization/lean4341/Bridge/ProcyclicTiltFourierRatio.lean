import Bridge.ProcyclicTiltFourierCuts

/-!
# The denominator and numerator share the same marked main term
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

local notation "J₀" => Joint E p n (j+1) (h₀) T
local notation "Z₀" => allZero E p n ξ (j+1) (h₀) T z
local notation "Y₁" => modelPairs E p d j n T hj ξ z test
local notation "f₁" => modelLabel E p d j n T ι hj ξ z
local notation "A₁" => scale E p d j n T hj ξ z
variable (v : Reading p (d+1) T) (a : Sampling.Cyclic p (n+1))

local notation "per₀" => perMark E p d j n T ι hj ξ z
local notation "c₀" => predicted E p d j n T ι hj ξ z
local notation "r₁" => ((p.val : ℝ) ^ (d+1-(j+1)+m))

theorem count_by_mark :
    Fourier.count (Y₁) (f₁) v =
      ((∑ a ∈ directions p n, (per₀) test v a : ℕ) : ℝ) := by
  let _ := Modes.finite_data E p d n (j+1) T ξ z (h₀)
  let _ := Fintype.ofFinite (D₀)
  unfold Fourier.count
  apply congrArg (Nat.cast (R := ℝ))
  rw [Finset.card_filter,modelPairs,Finset.sum_product,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  refine (@Finset.card_filter (D₀) (fun x : D₀ => (f₁) (x,a) = v)
    (fun _ => Classical.propDecidable _)
    (modelPoints E p d j n T hj ξ z test)).symm.trans ?_
  rw [perMark,Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply congrArg Finset.card
  ext x
  refine (@Finset.mem_filter (D₀) (fun x : D₀ => (f₁) (x,a) = v)
      (fun _ => Classical.propDecidable _) _ _).trans (Iff.trans ?_ Finset.mem_filter.symm)
  rw [mem_model,and_iff_right (mem_univ x)]
  rfl

theorem ratio (exact' : Trial.Exact E p d n (j+1) (h₀) T ξ z) :
    (c₀) true v = 1 / (r₁) * (c₀) false v := by
  have h : (∑ a ∈ directions p n, (per₀) false v a) =
      p.val ^ (d+1-(j+1)+m) * (∑ a ∈ directions p n, (per₀) true v a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => exact_mark E p d j n T ι hj ξ z v a exact'
  have nz : (r₁) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero)
  rw [predicted,predicted,count_by_mark,count_by_mark,h,Nat.cast_mul,Nat.cast_pow]
  rw [← mul_div_assoc,one_div,inv_mul_cancel_left₀ nz]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.count_by_mark
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.ratio
