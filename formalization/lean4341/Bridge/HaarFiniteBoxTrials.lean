import Bridge.HaarFiniteTrialTransfer
import Bridge.HaarFiniteSubboxes

/-!
# Using unrestricted box estimates in the marked trial criterion

Estimates can be proved on the larger family with denominator Z.
Only the histories in boxes satisfying R need an actual marked
extension, a dimension, a local profile and a matrix model.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

namespace ECPoints.Conductor.HaarFinite.Subboxes

open ECPoints.Statement Selmer Selmer.Boxes Selmer.Conductors
open scoped Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
    {G : Type} [CommGroup G] [Fintype G] {k : ℕ}
    (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
    (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
    (d m l : ℕ) (s M : Target d m → ℕ) (n : ℕ) {X τ : ℝ}
    {D B : Type} {I : D → Type} {Y L : (a : D) → I a → Type}
    [Fintype D] [Fintype B] [Nonempty B]
    [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    [∀ a i, Fintype (Y a i)] [∀ a i, DecidableEq (L a i)] [∀ a i, Fintype (L a i)]
    (R : D → Prop) (v : ∀ a i, Y a i → L a i)
    (mask : B → ∀ a : {a // R a}, (∀ i, L a.1 i) → I a.1 → Bool)
    (mark : Draw (fun a : {a // R a} => Y a.1) → MarkedExt G)
    (hmem : ∀ x, mark x ∈ MarkedSpace G X) (hinj : Function.Injective mark)
    (Z : ℕ) (hpos : 0 < Nat.card (MarkedSpace G X)) (hZ : Nat.card (MarkedSpace G X) ≤ Z)

/-- The loss and failure inequalities are measured on the full family of
paired draws. The marked data are supplied only on the restricted family. -/
theorem trialAt_of_counted
    (active : Pair (labels R v) → Prop) (discard : Pair v → Prop)
    (found : Target d m → Pair (labels R v) → Prop) (fail : Target d m → Pair v → Prop)
    (err : Target d m → ℚ)
    (hprep : Prepared ℓ twist d m l
      (PreBits.ofCountedBoxes (labels R v) mask mark hmem hinj Z hpos hZ) active
      (survives active (fun z => discard (includePair R v z)) found))
    (hcover : ∀ t z, ¬discard (includePair R v z) → active z → ¬found t z →
      fail t (includePair R v z))
    (hcost : ∀ t, Support.mass (paired (outsideMass Z Y) v) (fail t) ≤
      err t + (s t : ℚ) * (1 - 1 / (2 * (M t : ℚ))) ^ n)
    (hloss : (1 - (Fintype.card (Draw (fun a : {a // R a} => Y a.1)) : ℝ) / Z) +
      ((Support.mass (paired (outsideMass Z Y) v) discard + ∑ t, err t : ℚ) : ℝ) < τ) :
    TrialAt ℓ twist d m l s M n X τ := by
  let A := PreBits.ofCountedBoxes (labels R v) mask mark hmem hinj Z hpos hZ
  refine ⟨Pair (labels R v), B, inferInstance, inferInstance, inferInstance,
    A, active, fun z => discard (includePair R v z), found,
    fun t z => fail t (includePair R v z), err, hprep, hcover, ?_, ?_⟩
  · intro t
    exact (counted_mass_le R v Z _ (fail t) (fun _ h => h)).trans (hcost t)
  · have hS : (MarkedSpace G X).Finite := (Nat.card_pos_iff.mp hpos).2
    have hN : (MarkedSpace G X).Nonempty := Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp hpos).1
    refine lt_of_le_of_lt (add_le_add
      (PreBits.initialLoss_ofCountedBoxes (labels R v) mask mark hmem hinj Z hpos hZ hS hN _)
      (Rat.cast_le.mpr (add_le_add ?_ le_rfl))) hloss
    exact counted_mass_le R v Z _ discard (fun _ h => h)

end ECPoints.Conductor.HaarFinite.Subboxes

#print axioms ECPoints.Conductor.HaarFinite.Subboxes.trialAt_of_counted
