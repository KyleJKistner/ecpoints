import Bridge.ProcyclicTiltSlotSeed

/-!
# Uniform cost of arbitrary replacements within the original occupied intervals
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot
open Filter Finset
open scoped Topology Classical



open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000


variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ}

variable [Fintype ↥(MarkedSpace G X)] (K : Key G p d)
local notation "D₂" => Tilt.Record.block p d π E S hp hG hb (X := X) K
local notation "H₂" => Tilt.Record.panel p d π E S hp hG hb (X := X) K

variable (x : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K))
local notation "R₃" => Tree.Ordered.schedule (H₂) x
local notation "N₃" => kwConductor (fixedField x.val.val)
local notation "r₃" => reduced S (markedCoordinates p hp hG x.val)
local notation "P₃" => Schedule.place (R₃)
local notation "N₄" => kwConductor (IntermediateField.fixedField K.seed.ker)
variable (ready : BoxReady X (reduced S (markedCoordinates p hp hG x.val)))
    (b : Assignment p d π E S X K)
local notation "V₀" => Slot.valid p d π E S X K
local notation "W₀" => draw p d π E S hp hG hb K x
local notation "ρ₀" => (1 + (Real.log X)⁻¹ ^ 2 : ℝ)

theorem cardinal : K.m ≤ (r₃).1.val.primeFactors.card := by
  have le : (univ : Finset (Fin K.m)).card ≤ (r₃).1.val.primeFactors.card := by
    apply Finset.card_le_card_of_injOn (fun i => ((P₃) i).val)
    · exact fun i _ => (Split.mem_support (r₃) _).mp (covers p d π E S hp hG hb K x i)
    · exact fun _ _ _ _ e => (R₃).distinct (Subtype.ext e)
  simpa only [card_univ,Fintype.card_fin] using le

include ready in
theorem budget : ((N₃):ℝ) * (ρ₀)^K.m ≤ X := by
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_right (sq_nonneg _))
      (cardinal p d π E S hp hG hb K x)) (Nat.cast_nonneg _)).trans ?_
  let c := markedCoordinates p hp hG x.val
  have he : (N₃) = Tame.cost c.1 * Split.modulus (Split.chosen (Split.record S c.2)) *
      (r₃).1.val := by
    have h := reduced_conductor S c
    rw [show Tame.realize c = removeMark p hp hG x.val from realize_marked _ _ _ _] at h
    exact h
  have b₁ := (le_div_iff₀ (Split.cost_pos (Split.record S c.2))).mp ready.budget
  have b₂ := (le_div_iff₀ (cost_real_pos c.1)).mp b₁
  rw [he,Nat.cast_mul,Nat.cast_mul]
  exact le_trans (le_of_eq (by unfold Split.cost; ring)) b₂

include ready in
theorem fits :
    (((N₄) * ∏ i, (b i).val.1.val : ℕ) : ℝ) ≤ X := by
  have hp₀ (i : Fin K.m) : ((b i).val.1.val : ℝ) ≤ ((P₃) i).val * (ρ₀) := by
    rw [mul_comm]
    refine ((V₀ i (b i)).1.2).trans ?_
    exact (geomEnd_succ _ _ _).le.trans (mul_le_mul_of_nonneg_left
      ((W₀).slot i).2.1.le (by positivity))
  have hp₁ := prod_le_prod₀ (s := univ) (fun i _ => Nat.cast_nonneg (α := ℝ) (b i).val.1.val)
    (fun i _ => hp₀ i)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hp₁
  rw [Nat.cast_mul,Nat.cast_prod]
  refine (mul_le_mul_of_nonneg_left hp₁ (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc,← Nat.cast_prod,← Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_of_dvd (marked_modulus p hp hG x.val.val).1
      (disjoint_conductors p d π E S hp hG hb K x))) (by positivity)).trans
      (budget p d π E S hp hG hb K x ready)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.cardinal
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.budget
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.fits
