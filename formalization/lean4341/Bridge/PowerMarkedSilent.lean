import Bridge.PowerMarkedMultiplicity
import Bridge.PowerMarkedBands
import Bridge.PowerReplacementSilentMass

/-!
# Covering the marked sample with live silent intervals

Each interval comes with its own retained inertia, varying primes,
generator data and silent pivot. The scale L allows fixed coordinates
to be summed out. The multiplicity M controls overlap of the cells.
Neither parameter depends on the conductor cutoff in the application.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000

namespace ECPoints.Conductor.Primitive
open ECPoints.Statement ECPoints.Resample ECPoints.Global.RelativeVariety
open ECPoints.PowerLocal.Replacement ECPoints.PowerLocal
open ECPoints.Exclusion ECPoints.Global.NorthBridge
open Selmer.Support Filter HaarFinite
open scoped Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G] (hG : IsPGroup p.val G)
  (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (X : ℝ)
  {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℝ → ℕ)

open ECPoints.PowerLocal.Conditioning

structure SilentCover where
  ι : Type
  [finite : Fintype ι]
  m : ι → ℕ
  J : ∀ i, ConductorBands E (m i) ℓ
  P : ∀ i, (J i).SilentBand
  a : ι → ℕ
  Y : ι → ℝ
  y : ∀ i, Tame.Coordinates p (a i) G (Y i)
  live : ∀ i, (P i).Live (y i) odd X
  counting : ∀ i, ((J i).model (y i) odd).A.Counting

attribute [instance] SilentCover.finite

namespace SilentCover
variable {E p k odd ℓ X} (A : SilentCover E p k odd ℓ X) (L : ℕ)

def cell (i : A.ι) := (A.P i).keep (A.y i) odd X

def bands : BandFamily E p k ℓ X where
  ι := A.ι
  m := A.m
  J := A.J
  a := A.a
  Y := A.Y
  y := A.y
  w i := L * (A.P i).weight (A.y i) odd X
  pos i := mul_nonneg (Nat.cast_nonneg _) ((A.P i).weight_nonneg (A.y i) odd)
  keep := A.cell

theorem miss (φ : ↥(MarkedSpace G X)) :
    (A.bands L).missed odd hG φ ↔ ¬∃ i, A.cell i φ := by
  apply not_congr
  constructor
  · exact fun ⟨i,h,_⟩ => ⟨i,h⟩
  · exact fun ⟨i,h⟩ => ⟨i,h,(A.P i).keep_available (A.y i) odd hG h⟩

theorem measured (i : A.ι) :
    (((A.P i).weight (A.y i) odd X * ((A.J i).model (A.y i) odd).weight : ℚ) : ℝ) =
      prob (A.cell i) := by
  rw [(A.live i).measured (A.counting i)]
  simp only [prob,cell,Rat.cast_div,Rat.cast_natCast]

theorem total :
    ((A.bands L).total odd : ℝ) = (L : ℝ) * ∑ i, prob (A.cell i) := by
  change ((∑ i, (L : ℚ) * (A.P i).weight (A.y i) odd X *
    ((A.J i).model (A.y i) odd).weight : ℚ) : ℝ) = _
  simp_rw [mul_assoc, ← Finset.mul_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum,
    A.measured]

theorem bound [Fintype ↥(MarkedSpace G X)] {M : ℕ}
    (cap : MultiplicityLE A.cell M) : (A.bands L).total odd ≤ (L : ℚ) * M := by
  apply (Rat.cast_le (K := ℝ)).mp
  rw [A.total L, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast]
  exact mul_le_mul_of_nonneg_left (cap.total A.cell) (Nat.cast_nonneg _)

end SilentCover
end ECPoints.Conductor.Primitive

#print axioms ECPoints.Conductor.Primitive.SilentCover.miss
#print axioms ECPoints.Conductor.Primitive.SilentCover.total
#print axioms ECPoints.Conductor.Primitive.SilentCover.bound
