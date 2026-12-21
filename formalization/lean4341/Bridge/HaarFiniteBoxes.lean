import Bridge.HaarFiniteRestriction
import Selmer.PrimeAdvanceBoxes

/-!
# Fair switches on the archive's retained product boxes

Every fixed choice of a bit vector recovers the original marked marginal
before searching. The labels, positions and mark spaces may vary by box.
For an injective encoding with the conductor normalization the initial
loss is exactly the proportion of marked points outside the retained boxes.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite.PreBits

open ECPoints.Statement Selmer Selmer.Boxes Selmer.Conductors
open scoped Classical

variable {α B D : Type*} {S : Set α} {I : D → Type*}
  {X L : (d : D) → I d → Type*}
  [Fintype D] [∀ d, Fintype (I d)] [∀ d, DecidableEq (I d)]
  [∀ d i, Fintype (X d i)] [∀ d i, DecidableEq (L d i)] [∀ d i, Fintype (L d i)]
  (v : ∀ d i, X d i → L d i)
  (mask : B → ∀ d, (∀ i, L d i) → I d → Bool)
  (mark : Draw X → α) (hmem : ∀ x, mark x ∈ S)

/-- The distribution on the original boxes is the only counting input.
The two conditional copies may have arbitrary shared evaluation labels. -/
def ofBoxes (ρ : D → ℚ) (hρ : ∀ d, 0 ≤ ρ d)
    (hdom : ∀ x, Support.mass (Boxes.original ρ X) (fun y => mark y = x) ≤
      1 / (Nat.card S : ℚ)) : PreBits S (Pair v) B where
  weight := paired ρ v
  draw z b := mark (choose v (mask b) z)
  original x := Support.mass (Boxes.original ρ X) (fun y => mark y = x)
  mem _ _ := hmem _
  nonneg := paired_nonneg ρ v hρ
  fixed b x := by
    simpa only [Support.mass, mul_ite, mul_one, mul_zero] using
      chosen_mean ρ v (mask b) (fun y => if mark y = x then 1 else 0)
  dominated := hdom

/-- For an injective encoding of original boxes, every represented marked
point has the mass of exactly one atom. -/
theorem mark_mass (hinj : Function.Injective mark) (Z : ℕ) (x : α) :
    Support.mass (Boxes.original (outsideMass Z X) X) (fun y => mark y = x) =
      if x ∈ Set.range mark then 1 / (Z : ℚ) else 0 := by
  rw [Support.mass]
  by_cases hx : x ∈ Set.range mark
  · obtain ⟨y, rfl⟩ := hx
    rw [ite_eq_left (Set.mem_range_self y), Finset.sum_eq_single y]
    · simp [atom]
    · exact fun z _ hz => ite_eq_right fun he => hz (hinj he)
    · simp
  · rw [ite_eq_right hx]
    exact Finset.sum_eq_zero fun y _ => ite_eq_right fun hy => hx ⟨y, hy⟩

/-- The standard outside weight is the number of tuples divided by the
size of the original marked sample. -/
def ofInjectiveBoxes (hinj : Function.Injective mark) : PreBits S (Pair v) B :=
  ofBoxes v mask mark hmem (outsideMass (Nat.card S) X)
    (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun x => by
      rw [mark_mass mark hinj]
      split
      · exact le_rfl
      · exact div_nonneg zero_le_one (Nat.cast_nonneg _))

theorem original_ofInjectiveBoxes (hinj : Function.Injective mark) (x : α) :
    (ofInjectiveBoxes v mask mark hmem hinj).original x =
      if x ∈ Set.range mark then 1 / (Nat.card S : ℚ) else 0 :=
  mark_mass mark hinj (Nat.card S) x

/-- In the injective case, only points outside the boxes contribute to
the initial loss. No positivity assumption on the dimension stratum. -/
theorem initialLoss_ofInjectiveBoxes (hinj : Function.Injective mark) (hS : S.Finite)
    (keep : α → Prop) :
    (ofInjectiveBoxes v mask mark hmem hinj).initialLoss keep =
      uniformProb S (fun x => keep x ∧ x ∉ Set.range mark) := by
  let := hS.fintype
  rw [initialLoss, prob_eq_expect hS, prob_eq_expect hS, uniformExpect, uniformExpect,
    tsum_fintype, tsum_fintype, tsum_fintype, Finset.sum_div, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [original_ofInjectiveBoxes]
  by_cases hk : keep x.1 <;> by_cases hx : x.1 ∈ Set.range mark <;> simp [hk, hx]

end ECPoints.Conductor.HaarFinite.PreBits

#print axioms ECPoints.Conductor.HaarFinite.PreBits.ofBoxes
#print axioms ECPoints.Conductor.HaarFinite.PreBits.mark_mass
#print axioms ECPoints.Conductor.HaarFinite.PreBits.initialLoss_ofInjectiveBoxes
