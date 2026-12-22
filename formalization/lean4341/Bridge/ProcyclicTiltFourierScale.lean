import Bridge.ProcyclicTiltFourierCuts

/-!
# The marked denominator cannot be thinner than one joint linear and Kummer fibre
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

open scoped MatrixGroups
def size (b : ℕ) : ℕ := b * Nat.card SL(2,ZMod p) * p.val^(d+1) * p.val^4

theorem size_pos {b : ℕ} (hb : 0 < b) : 0 < size p d b :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb Nat.card_pos) (pow_pos p.property.pos _))
    (pow_pos p.property.pos _)

theorem joint_bound :
    Nat.card (J₀) ≤ Nat.card SL(2,ZMod p) * (p.val ^ (j+1)) ^ T.card := by
  have he := Nat.card_le_card_of_injective _ (pair E p n (j+1) T (h₀)).range.subtype_injective
  rw [Nat.card_prod,Record.Kummer.labels_card,Nat.card_eq_fintype_card (α := ↥T),
    Fintype.card_coe] at he
  exact he

theorem scale_bound {b : ℕ} (hb : p.val^(n+1) ≤ b) (hd : j ≤ d) (hm : m ≤ 2)
    (exact' : Trial.Exact E p d n (j+1) (h₀) T ξ z) :
    (A₁) ≤ size p d b * (p.val:ℝ)^((d+1)*T.card) := by
  obtain ⟨f,_,_⟩ := exact'
  have hL : Nat.card (ZMod (p.val^(n+1)))ˣ ≤ b := by
    have h := Nat.card_le_card_of_injective _ (Units.val_injective (α := ZMod (p.val^(n+1))))
    rw [Nat.card_zmod] at h
    exact h.trans hb
  have he := joint_bound E p j n T hj
  have ht : (p.val ^ (j+1)) ^ T.card ≤ p.val ^ ((d+1)*T.card) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right p.property.pos (Nat.mul_le_mul_right _ (Nat.succ_le_succ hd))
  have hf : Nat.card (D₀) * Nat.card (ZMod (p.val^(n+1)))ˣ ≤
      size p d b * p.val ^ ((d+1)*T.card) := by
    rw [Nat.card_congr f,Nat.card_prod,Record.tuple_card,Fintype.card_fin,
      Conditions,Nat.card_prod,Sampling.cyclic_card]
    apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (he.trans (Nat.mul_le_mul_left _ ht)))
      (Nat.pow_le_pow_right p.property.pos (show 2*m ≤ 4 by omega))) hL)
    unfold size
    exact le_of_eq (by ring)
  unfold scale
  exact_mod_cast hf

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.size_pos
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.joint_bound
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.scale_bound
