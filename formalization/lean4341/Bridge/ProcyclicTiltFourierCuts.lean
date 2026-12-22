import Bridge.ProcyclicTiltFourierImage
import Bridge.ProcyclicTiltPrimeExact

/-!
# Exact relative factors on every feasible projection, allowing dependent Kummer coordinates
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

def target (x : J₀) : Prop :=
  width p (Matrix.toLin' x.val.1.val) = 1 ∧ (M₀) a (decode p (j+1) T x.val.2) = v

def perMark : ℕ :=
  Nat.card {x : D₀ // (C₀) x ∧ (M₀) a ((V₀) x) = v}

local notation "Q₀" => target E p d j n T ι hj v a
local notation "per₀" => perMark E p d j n T ι hj ξ z

theorem exact_mark (exact' : Trial.Exact E p d n (j+1) (h₀) T ξ z) :
    (per₀) false v a = p.val ^ (d+1-(j+1)+m) * (per₀) true v a := by
  obtain ⟨f,hf,tests⟩ := exact'
  have hx := (tests (Q₀)).2 (fun _ h => h.1)
  have hu (x : D₀) :
      (Q₀) (f x).1.1 ↔
        width p (action E p (level p n) z (sides p n ξ (j+1) (h₀) T) x) = 1 ∧
          (M₀) a ((V₀) x) = v := by
    obtain ⟨g,rfl⟩ := qmap_onto E p (level p n) z (sides p n ξ (j+1) (h₀) T) x
    rw [hf]
    rfl
  have he (x : D₀) : (f x).1.2 = x.val.2.1 := by
    obtain ⟨g,rfl⟩ := qmap_onto E p (level p n) z (sides p n ξ (j+1) (h₀) T) x
    rw [hf]
    rfl
  refine Eq.trans ?_ (hx.trans (congrArg (fun l : ℕ => p.val ^ (d+1-(j+1)+m) * l) ?_))
  · apply Nat.card_congr
    apply (Equiv.refl _).subtypeEquiv
    intro x
    simp only [Modes.checked,Bool.false_eq_true,false_implies,and_true,Equiv.refl_apply,hu]
  apply Nat.card_congr
  apply (Equiv.refl _).subtypeEquiv
  intro x
  simp only [Modes.checked,true_implies,Equiv.refl_apply,hu,he]
  exact ⟨fun h => ⟨⟨h.1.1.1,h.1.2,h.2⟩,h.1.1.2⟩,fun h => ⟨⟨⟨h.1.1,h.2⟩,h.1.2.1⟩,h.1.2.2⟩⟩

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.target
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.perMark
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.exact_mark
