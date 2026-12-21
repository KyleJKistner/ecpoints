import Bridge.PowerAssignedSample
import Bridge.PowerWideTight
import Bridge.HaarFiniteKW

/-!
# A finite comparison on the original conductor sample

Rows carry fixed inertia. Each row may have its own retained set,
number of choices of the silent mark and precision in the atom count.
Only the total missing mass and the sum of row costs enter the result.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8400
set_option synthInstance.maxHeartbeats 320000

namespace ECPoints.Conductor.Primitive
open ECPoints.Statement ECPoints.Resample ECPoints.PowerLocal.Replacement
open ECPoints.Curve.Sampling (Reading)
open Selmer.Support HaarFinite
open scoped Classical

variable {α : Type} {S : Set α}

def unitMass (S : Set α) (_ : S) : ℚ := 1 / Nat.card S

theorem unit_total (h : S.Finite) :
    letI := h.fintype
    ∑ x : S, unitMass S x ≤ 1 := by
  let := h.fintype
  rw [show (∑ x : S, unitMass S x) = ∑ _ : S, (1:ℚ) / Nat.card S from rfl,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    ← mul_div_assoc, mul_one]
  exact div_self_le_one _

theorem unit_event (h : S.Finite) (P : α → Prop) :
    letI := h.fintype
    uniformProb S P = (mass (unitMass S) (fun x => P x.1) : ℝ) := by
  let := h.fintype
  unfold uniformProb mass unitMass
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Set.mem_ofPred_eq,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one,
    Rat.cast_div, Rat.cast_natCast]

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  {G : Type} [CommGroup G] [Fintype G]
  (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (X : ℝ)

structure SilentTable where
  D : Type
  [finite : Fintype D]
  seed : D → Assignment E p k
  rows : ∀ d, Fibre (Reading p (k+1) (seed d).kept)
  mark : Before rows → ↥(MarkedSpace G X)
  fits : Fits (old rows) mark (unitMass (MarkedSpace G X))
  reads : ∀ x, (seed x.1).Reads ((rows x.1).read x.2) (ℓ.comp (mark x).val.val)

attribute [instance] SilentTable.finite

namespace SilentTable
variable {E p k ℓ X} (T : SilentTable E p k ℓ X)

def output (y : After T.rows) := (T.seed y.1).assign y.2.2
def cost := ∑ d, (T.rows d).cost

theorem total (odd : 3 ≤ p.val) (hG : IsPGroup p.val G) :
    ∑ y, fresh T.rows y ≤ 1 := by
  have hf := markedSpace_finite (Patching.marked_kw p odd hG) X
  let := hf.fintype
  rw [same_total]
  exact T.fits.total.trans (unit_total hf)


theorem probability (odd : 3 ≤ p.val) (hG : IsPGroup p.val G)
    {Ω : Type} [Fintype Ω] {μ : Ω → ℚ}
    {put : Ω → After T.rows} (keep : Fits μ put (fresh T.rows))
    (P : LocalProfile E p k → Prop) :
    uniformProb (MarkedSpace G X) (fun φ => P (profileOf E p k (ℓ.comp φ.1))) ≤
      (mass μ (fun ω => P (T.output (put ω)).retained) : ℝ) +
        ((1 - (∑ ω, μ ω) + T.cost : ℚ) : ℝ) := by
  have hf := markedSpace_finite (Patching.marked_kw p odd hG) X
  let := hf.fintype
  rw [unit_event hf, ← Rat.cast_add]
  apply Rat.cast_le.mpr
  have h := two_cuts T.rows T.fits keep
    (fun x => P (profileOf E p k (ℓ.comp x.val.val)))
    (fun d z => P ((T.seed d).assign z).retained)
    (fun x => iff_of_eq (congrArg P ((T.seed x.1).reads_profile (T.reads x))))
  unfold output cost
  linarith only [h,unit_total hf]

end SilentTable
end ECPoints.Conductor.Primitive

#print axioms ECPoints.Conductor.Primitive.SilentTable.total
#print axioms ECPoints.Conductor.Primitive.SilentTable.probability
