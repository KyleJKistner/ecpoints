import Bridge.PowerReplacementSparseIdealInput
import Bridge.PowerReplacementSparsePlaced

/-!
# Coprime-image tightness with an ordinary prime-ideal estimate

The only prime-counting input compares the numbers of prime ideals of
absolute norm ≤ t over the tested field and over ℚ. Reversing the argument
gives equivalence to the splitting-only hypothesis with adjusted constants.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1820000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000

namespace ECPoints.Conductor.Primitive
open ECPoints.Statement ECPoints.Resample ECPoints.Global.RelativeVariety
open ECPoints.PowerLocal.Replacement ECPoints.PowerLocal
open ECPoints.Exclusion ECPoints.Global.NorthBridge
open Selmer.Support Filter HaarFinite
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ConductorBands.SilentBand

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G] (hG : IsPGroup p.val G)
  (ℓ : G →* Multiplicative (ZMod (p.val^(k+1))))

def PrimeIdealInput (g : ℕ) : Prop :=
  ∃ (U : Type) (good : ℕ → Prop) (F : BadFields U good) (cut : ℝ → ℕ)
    (S : PrimeSet), (∀ q, MarkedData.bad E p q → q ∈ ({p} ∪ S : PrimeSet)) ∧
    Tendsto cut atTop atTop ∧
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧
      ∀ᶠ X : ℝ in atTop, Replacement.Split.IdealEstimate E p S g F cut c K X

include odd hi in
theorem identity_iff_ideals (g : ℕ) : IdentityInput E p g ↔ PrimeIdealInput E p g := by
  constructor
  · rintro ⟨U,good,F,cut,S,hb,top,c,K,hc,_,hK,hest⟩
    refine ⟨U,good,F,cut,S,hb,top,c,Sparse.idealConstant (3 * K) 0,hc,
      Sparse.idealConstant_nonneg _ (by positivity),?_⟩
    filter_upwards [hest,Split.ideals_of_identity E p S g F cut hb odd hi c hK]
      with X h transport
    exact transport h
  · rintro ⟨U,good,F,cut,S,hb,top,c,K,hc,hK,hest⟩
    let b := min (c / 2) (1 / 2)
    have hbc : b < c := (min_le_left _ _).trans_lt (half_lt_self hc)
    refine ⟨U,good,F,cut,S,hb,top,b,Sparse.idealConstant K ({p} ∪ S : PrimeSet).card,
      lt_min (half_pos hc) (by norm_num),min_le_right _ _,
      Sparse.idealConstant_nonneg _ hK,?_⟩
    filter_upwards [hest,Split.identity_of_ideals E p S g F cut hb odd hi hK hbc]
      with X h transport
    exact transport h

variable [Nontrivial G]

include hi in
theorem placed_of_ideals {g : ℕ} (size : Nat.card G ≤ g)
    (hd : ¬ p.val ∣ Nat.card (Curve.residual E p).asGroupHom.range)
    (h : PrimeIdealInput E p g) : PlacedInput E p k odd hG ℓ :=
  placed_of_identity E p k odd hi hG ℓ size hd ((identity_iff_ideals E p odd hi g).mpr h)

include hi hG in
theorem tight_of_ideals {g : ℕ} (size : Nat.card G ≤ g) (sur : Function.Surjective ℓ)
    (hd : ¬ p.val ∣ Nat.card (Curve.residual E p).asGroupHom.range)
    (h : PrimeIdealInput E p g) :
    TightAt ℓ (family E p k odd ℓ) := by
  have placed := placed_of_ideals E p k odd hi hG ℓ size hd h
  obtain ⟨_,_,F,T,S,_,covers,top,tests⟩ := silent_of_placed E p k odd hi hG ℓ sur placed
  exact tight_of_silent E p k odd hi hG ℓ F T S covers top tests

end ECPoints.Conductor.Primitive

#print axioms ECPoints.Conductor.Primitive.identity_iff_ideals
#print axioms ECPoints.Conductor.Primitive.placed_of_ideals
#print axioms ECPoints.Conductor.Primitive.tight_of_ideals
