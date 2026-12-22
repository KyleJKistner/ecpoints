import Bridge.PowerBadConductor
import Bridge.HaarFiniteMarkedLimit

/-!
# A uniform divisor bound for the tame part of a marked conductor

The comparison is at the original cutoff X. Deleting the wild label
costs at most a constant depending only on the coefficient prime and group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6400

namespace ECPoints.Exclusion.Pair
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame Filter Topology
open Selmer.Support
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G]
  (p : Nat.Primes) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
  {X : ℝ}

def tame (φ : ↥(MarkedSpace G X)) : ℕ := (markedCoordinates p hp hG φ).2.1.val

theorem factor (φ : ↥(MarkedSpace G X)) :
    ∃ a : ℕ, kwConductor (fixedField φ.val) = p.val ^ a * tame p hp hG φ := by
  let y := markedCoordinates p hp hG φ
  have e : combine y.1 y.2 = φ.val.val := congrArg Subtype.val (realize_marked p hp hG φ)
  have h := exact_conductor y.1 y.2
  rw [e] at h
  unfold cost at h
  exact ⟨_,h⟩

theorem total_lower (X : ℝ) : D_sum G {p} X ≤ total p hG X := by
  let w : Choices p (level p hG) G := 1
  have hw : cost w = 1 := Nat.eq_one_of_dvd_one
    (cost_dvd (f:=1) (m:=1) ⟨Nat.one_pos,fun _ _ => rfl⟩ (fun _ _ => rfl))
  have hh := Finset.single_le_sum
    (f := fun v : Choices p (level p hG) G => D_sum G {p} (X / (cost v : ℝ)))
    (fun _ _ => D_sum_nonneg G _ _) (Finset.mem_univ w)
  simpa only [total,hw,Nat.cast_one,div_one] using hh

def multiplicity (p : Nat.Primes) (hG : IsPGroup p.val G) :=
  (Fintype.card (Choices p (level p hG) G) : ℝ)

theorem multiplicity_pos : 0 < multiplicity p hG := Nat.cast_pos.mpr Fintype.card_pos

theorem count (hx : 0 ≤ X) (u : ℕ) :
    (Nat.card {φ : ↥(MarkedSpace G X) // u ∣ tame p hp hG φ} : ℝ) ≤
      multiplicity p hG * D_div_sum G {p} u X := by
  let A := fun w : Choices p (level p hG) G => Sample G {p} (X / (cost w : ℝ))
  let P := fun (w : Choices p (level p hG) G) (x : A w) => u ∣ x.1.val
  have hi : Function.Injective (markedCoordinates (X:=X) p hp hG) :=
    (allEquiv p hp hG X).symm.injective.comp (removeMark p hp hG).injective
  have h : Nat.card {φ : ↥(MarkedSpace G X) // u ∣ tame p hp hG φ} ≤
      Nat.card {x : Sigma A // P x.1 x.2} :=
    Nat.card_le_card_of_injective (fun φ => ⟨markedCoordinates p hp hG φ.val, φ.property⟩)
      (fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he)))
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Mixture.card_event P,Nat.cast_sum]
  apply le_trans (b := ∑ _w : Choices p (level p hG) G, D_div_sum G {p} u X)
  · refine Finset.sum_le_sum fun w _ => ?_
    dsimp only [P,A]
    rw [conductor_count G {p} (fun m => u ∣ m)]
    have hl : X / (cost w : ℝ) ≤ X :=
      div_le_self hx (by exact_mod_cast Nat.succ_le_of_lt (cost_pos w))
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono hl)))
      (fun _ _ _ => conductorWeight_nonneg G _ _)
  · simp [multiplicity]

end ECPoints.Exclusion.Pair
#print axioms ECPoints.Exclusion.Pair.factor
#print axioms ECPoints.Exclusion.Pair.count
