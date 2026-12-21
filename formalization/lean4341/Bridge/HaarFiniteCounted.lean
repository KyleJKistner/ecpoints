import Bridge.HaarFiniteSurjective
import Bridge.HaarFiniteSubboxes

/-!
# Counting surjective boxes with the original denominator

The deficit is the mass outside the retained product boxes plus the
mass of non-surjective tuples inside them. No rescaling of the original
per-tuple weights is required.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6600

namespace ECPoints.Conductor.HaarFinite.Fibres.Pattern
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement Selmer Selmer.Boxes Selmer.Conductors
open scoped Classical

variable {G : Type} [CommGroup G] {D B : Type*} {I : D → Type*}
  {X L : (d : D) → I d → Type*} {A : Draw X → GQ →* G} (P : Pattern A)
  [Fintype D] [∀ d, Fintype (I d)] [∀ d, DecidableEq (I d)]
  [∀ d i, Fintype (X d i)]

theorem card_split :
    Fintype.card P.Retained + Fintype.card {x : Draw X // ¬Function.Surjective (A x)}
      = Fintype.card (Draw X) := by
  have h := Fintype.card_congr (Equiv.sumCompl (fun x : Draw X => Function.Surjective (A x)))
  rw [Fintype.card_sum] at h
  rw [Fintype.card_congr P.equiv]
  exact h

theorem deficit (Z : ℕ) :
    1 - (Fintype.card P.Retained : ℝ) / Z =
      1 - (Fintype.card (Draw X) : ℝ) / Z +
        (Fintype.card {x : Draw X // ¬Function.Surjective (A x)} : ℝ) / Z := by
  rw [← P.card_split, Nat.cast_add, add_div]
  ring

variable [Fintype G] [∀ d i, DecidableEq (L d i)] [∀ d i, Fintype (L d i)]
  (v : ∀ d i, X d i → L d i) (mask : B → ∀ d, (∀ i, L d i) → I d → Bool)
  (lc : ∀ x : Draw X, IsLocallyConstant (A x)) (hinj : Function.Injective A)
  {Y : ℝ} (bound : ∀ x : Draw X, Function.Surjective (A x) →
    (kwConductor (IntermediateField.fixedField (A x).ker) : ℝ) ≤ Y)
  (Z : ℕ) (hpos : 0 < Nat.card (MarkedSpace G Y)) (hZ : Nat.card (MarkedSpace G Y) ≤ Z)

/-- Keep the all-map denominator Z and retain exactly surjective boxes. -/
def counted : PreBits (MarkedSpace G Y) (Pair (Subboxes.labels P.onto v)) B :=
  PreBits.ofCountedBoxes (Subboxes.labels P.onto v) (fun b d => mask b d.val)
    (P.mark lc) (P.mark_mem lc bound) (P.mark_injective lc hinj) Z hpos hZ

theorem loss [Fintype B] [Nonempty B] (keep : MarkedExt G → Prop) :
    (P.counted v mask lc hinj bound Z hpos hZ).initialLoss keep ≤
      1 - (Fintype.card (Draw X) : ℝ) / Z +
        (Fintype.card {x : Draw X // ¬Function.Surjective (A x)} : ℝ) / Z := by
  have hS : (MarkedSpace G Y).Finite := (Nat.card_pos_iff.mp hpos).2
  have hN : (MarkedSpace G Y).Nonempty := Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp hpos).1
  rw [← P.deficit Z]
  exact PreBits.initialLoss_ofCountedBoxes (Subboxes.labels P.onto v)
    (fun b d => mask b d.val) (P.mark lc) (P.mark_mem lc bound) (P.mark_injective lc hinj)
    Z hpos hZ hS hN keep

end ECPoints.Conductor.HaarFinite.Fibres.Pattern

#print axioms ECPoints.Conductor.HaarFinite.Fibres.Pattern.card_split
#print axioms ECPoints.Conductor.HaarFinite.Fibres.Pattern.deficit
#print axioms ECPoints.Conductor.HaarFinite.Fibres.Pattern.loss
