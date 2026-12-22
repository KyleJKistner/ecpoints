import Bridge.ProcyclicTiltFourierBalance
import Bridge.ProcyclicTiltModeMass

/-!
# Finite marked model with the full inertia multiplicity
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

def modelPoints : Finset (D₀) := by
  let _ := Modes.finite_data E p d n (j+1) T ξ z (h₀)
  let _ := Fintype.ofFinite (D₀)
  exact Finset.univ.filter (C₀)

def modelPairs : Finset (D₀ × W) :=
  modelPoints E p d j n T hj ξ z test ×ˢ directions p n

def modelLabel (x : D₀ × W) : U :=
  (M₀) x.2 ((V₀) x.1)

def modelCount (e : ℕ) : ℝ :=
  Nat.card {x : D₀ // (C₀) x ∧ (k₁) e ((V₀) x)}

def scale : ℝ := B₀

local notation "Y₁" => modelPairs E p d j n T hj ξ z test
local notation "f₁" => modelLabel E p d j n T ι hj ξ z
local notation "m₁" => modelCount E p d j n T ι hj ξ z test ψ

theorem mem_model (x : D₀) :
    x ∈ modelPoints E p d j n T hj ξ z test ↔ (C₀) x := by
  simp only [modelPoints,mem_filter,mem_univ,true_and]

theorem scale_pos : 0 < scale E p d j n T hj ξ z := by
  let _ := Modes.finite_data E p d n (j+1) T ξ z (h₀)
  exact mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)

def predicted (v : Reading p (d+1) T) : ℝ :=
  Fourier.count (Y₁) (f₁) v / scale E p d j n T hj ξ z

theorem model_transform :
    transform (Y₁) (f₁) ψ = (balance p n (m₁) : ℂ) := by
  let _ := Modes.finite_data E p d n (j+1) T ξ z (h₀)
  let _ := Fintype.ofFinite (D₀)
  rw [transform,modelPairs,Finset.sum_product]
  change (∑ x ∈ modelPoints E p d j n T hj ξ z test, ∑ a ∈ directions p n,
    ψ (Additive.ofMul ((M₀) a ((V₀) x)))) = _
  simp_rw [finite_identity p d j n T ι hj ψ]
  rw [sum_terms p n _ (fun e x => (k₁) e ((V₀) x))]
  apply congrArg Complex.ofReal
  apply congrArg (balance p n)
  funext e
  unfold modelCount
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply congrArg (Nat.cast (R := ℝ))
  apply congrArg Finset.card
  ext x
  simp only [mem_filter,mem_model,mem_univ,true_and]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.mem_model
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.scale_pos
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.predicted
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.model_transform
