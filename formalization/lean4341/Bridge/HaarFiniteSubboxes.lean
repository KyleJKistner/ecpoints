import Bridge.HaarFiniteNormalization

/-!
# Passing paired failure estimates to a retained family of boxes

The outside predicate can, for instance, mean that the fixed inertia
subgroups generate G. The unrestricted weights are preserved, including
the all-map denominator, and no estimate conditional on surjectivity is
needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

namespace ECPoints.Conductor.HaarFinite.Subboxes

open Selmer Selmer.Boxes Selmer.Conductors Selmer.Exposure
open scoped Classical

variable {D : Type*} {I : D → Type*} {X L : (d : D) → I d → Type*}
  (R : D → Prop) (v : ∀ d i, X d i → L d i)

abbrev labels (d : {d // R d}) := v d.1

/-- Forget the proof that the outside box was retained. -/
def includePair (z : Pair (labels R v)) : Pair v := ⟨z.1.val, z.2⟩

variable [Fintype D] [∀ d, Fintype (I d)] [∀ d, DecidableEq (I d)]
  [∀ d i, Fintype (X d i)] [∀ d i, DecidableEq (L d i)] [∀ d i, Fintype (L d i)]
  (ρ : D → ℚ)

omit [Fintype D] [∀ d i, Fintype (L d i)] in
@[simp] theorem paired_include (z : Pair (labels R v)) :
    paired (fun d : {d // R d} => ρ d.1) (labels R v) z =
      paired ρ v (includePair R v z) := rfl

/-- Exact pullback identity for each event on paired draws. -/
theorem paired_mass_eq (E : Pair v → Prop) :
    Support.mass (paired (fun d : {d // R d} => ρ d.1) (labels R v))
        (fun z => E (includePair R v z)) =
      Support.mass (paired ρ v) (fun z => R z.1 ∧ E z) := by
  rw [Support.mass, Support.mass, Fintype.sum_sigma, Fintype.sum_sigma]
  have hd (d : D) :
      (∑ y : Outcome (v d), @ite ℚ (R d ∧ E ⟨d, y⟩) (Classical.propDecidable _) (paired ρ v ⟨d, y⟩) 0) =
        if R d then ∑ y : Outcome (v d), if E ⟨d, y⟩ then paired ρ v ⟨d, y⟩ else 0
        else 0 := by
    by_cases hr : R d <;> simp [hr]
  symm
  refine (Finset.sum_congr rfl (fun d _ => hd d)).trans ?_
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := R) (fun _ => by simp)]
  · rfl

/-- A bound on all paired draws controls any event covered after restriction. -/
theorem paired_mass_le (hρ : ∀ d, 0 ≤ ρ d)
    (F : Pair (labels R v) → Prop) (E : Pair v → Prop)
    (h : ∀ z, F z → E (includePair R v z)) :
    Support.mass (paired (fun d : {d // R d} => ρ d.1) (labels R v)) F ≤
      Support.mass (paired ρ v) E := by
  have hn (d : {d // R d}) : 0 ≤ ρ d.1 := hρ d.1
  refine (Support.mass_mono (paired_nonneg _ (labels R v) hn) h).trans ?_
  rw [paired_mass_eq]
  exact Support.mass_mono (paired_nonneg ρ v hρ) (fun _ h => h.2)

/-- Transfer with exactly the archived outside weight, for arbitrary
all-map denominator Z. -/
theorem counted_mass_le (Z : ℕ)
    (F : Pair (labels R v) → Prop) (E : Pair v → Prop)
    (h : ∀ z, F z → E (includePair R v z)) :
    Support.mass (paired (outsideMass Z (fun d : {d // R d} => X d.1)) (labels R v)) F ≤
      Support.mass (paired (outsideMass Z X) v) E :=
  paired_mass_le R v (outsideMass Z X)
    (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) F E h

end ECPoints.Conductor.HaarFinite.Subboxes

#print axioms ECPoints.Conductor.HaarFinite.Subboxes.paired_mass_eq
#print axioms ECPoints.Conductor.HaarFinite.Subboxes.paired_mass_le
#print axioms ECPoints.Conductor.HaarFinite.Subboxes.counted_mass_le
