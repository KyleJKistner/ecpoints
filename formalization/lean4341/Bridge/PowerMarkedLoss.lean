import Bridge.PowerMarkedSilent
import Bridge.PowerMarkedBandLimit
import Bridge.PowerReplacementSilentExcess
import Bridge.HaarFiniteSmallEvents

/-!
# From a silent-site test to the total cost of a cover

The probability of failure is measured before any choice of cell.
The multiplicity of the original marks is the only overlap factor.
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

namespace SilentCover
variable {E p k odd ℓ X} (A : SilentCover E p k odd ℓ X) (L : ℕ)

theorem overrun :
    (A.bands L).overrun odd hG =
      ∑ i, (A.P i).excess (A.y i) odd hG X L := by
  unfold BandFamily.overrun
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  rfl

def Small (Good : ↥(MarkedSpace G X) → Prop) (ε : ℝ) : Prop :=
  ∀ i (x : (A.P i).Draw (A.y i) odd), Good ((A.live i).mark x) →
    (A.P i).variation (A.y i) odd ((A.P i).core (A.y i) odd x) L ≤ ε

variable [Fintype ↥(MarkedSpace G X)] {M : ℕ} {ε : ℝ}
  {Good : ↥(MarkedSpace G X) → Prop}

theorem overrun_le (cap : MultiplicityLE A.cell M) (he : 0 ≤ ε)
    (small : A.Small L Good ε) :
    ((A.bands L).overrun odd hG : ℝ) ≤ M * (ε + prob (fun φ => ¬Good φ)) := by
  rw [A.overrun hG L, Rat.cast_sum]
  apply cap.sum_loss A.cell he (fun φ => ¬Good φ)
  intro i
  rw [← A.measured i]
  exact (A.live i).excess_le hG L ε Good (small i) (A.counting i) he

theorem loss (cap : MultiplicityLE A.cell M) (he : 0 ≤ ε)
    (found : ∀ φ, Good φ → ∃ i, A.cell i φ) (small : A.Small L Good ε) :
    prob ((A.bands L).missed odd hG) + ((A.bands L).overrun odd hG : ℝ) ≤
      prob (fun φ => ¬Good φ) + M * (ε + prob (fun φ => ¬Good φ)) := by
  refine add_le_add (Tame.prob_le_of_imp ?_) (A.overrun_le hG L cap he small)
  exact fun φ h hg => (A.miss hG L φ).mp h (found φ hg)

end SilentCover
end ECPoints.Conductor.Primitive

#print axioms ECPoints.Conductor.Primitive.SilentCover.overrun
#print axioms ECPoints.Conductor.Primitive.SilentCover.loss
