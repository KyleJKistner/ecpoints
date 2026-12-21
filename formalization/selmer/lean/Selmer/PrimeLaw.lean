import Selmer.Discrepancy
import Selmer.Large
import Selmer.ClassCounts

/-!
# Conditional prime-selection law from bounded-degree class counts

The endpoint input is unconditioned. It is required only for individual
conjugacy classes in groups with at most D p^k elements. One cutoff
works for all possible marked intervals, labels and feasible conditions
in the theorem. A mass bound can replace the vector length bound.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Marked
open Fintype Selection Selection.Model
open scoped Classical

theorem conditional_prime_law {m r D Q : ℕ} (hm : 0 < m) (hr : 0 < r)
    (hD : 0 < D) (hQ : 0 < Q) (d c b₀ l : ℕ) {ε K : ℚ} (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀,
      ∀ {G M A B Y : Type} {p k : ℕ}
        [Fintype G] [Fintype M] [Fintype A] [Fintype B] [DecidableEq B]
        [Group G] [Group M] [NeZero p] [Fintype Y]
        (L : Model G M A B p k) (I : Interval) (H : ℚ) (g : Y → G) (live : Y → Prop)
        (a : Vec B p k) (W : A → Prop)
        {S : Vec B p k → Type} [∀ u, Group (S u)] [∀ u, Fintype (S u)]
        (J : ∀ u, ClassCounts.Scalar L u (S u)),
      card M ≤ D → p^k ≤ Q → Function.Surjective L.cl → Atoms.ClassLabel L.cl →
      (card {y // ¬live y} : ℚ) ≤ I.loss →
      (∀ u, card (S u) ≤ D * p^k → ClassCounts.Endpoints (J u).τ g live I) →
      Increments I H (Rates.scale m T) (Rates.loss d c T) →
      (∃ s, L.condition a W s) →
      (card B ≤ T^2 + b₀ ∨ Rates.scale r T ≤ Rates.scale m T * L.den (uniform G) a W) →

      K * Rates.loss l 0 T < (card (Cell L g a W) : ℚ) ∧
      (T : ℚ)^2 * (∑ x, |Discrepancy.delta L a W g live x|) < ε ∧
      (∀ E : A → Prop, (∃ s, L.condition a (fun x => W x ∧ E x) s) →
        1 / (2 * (D : ℚ)) <
          Exposure.uniform (fun y : Cell L g a W => value L g live (hit E) y.val)) := by
  obtain ⟨N,hN⟩ := prime_selection.{0,0,0,0} hm hD hQ d c b₀ l hε hK
  obtain ⟨P,hP⟩ := selection_by_mass.{0,0,0,0} hm hr hD Q d c l hε hK
  refine ⟨max N P, ?_⟩
  intro T hT G M A B Y p k _ _ _ _ _ _ _ _ _ L I H g live a W S _ _ J
    hdeg hq hcl classes delete cls hs ha budget
  have data := ClassCounts.bounded_counts L g live I J hdeg classes delete cls
  rcases budget with hb | hw
  · obtain ⟨size,means,events⟩ := hN T ((le_max_left _ _).trans hT) L I H g live a W
      hb hdeg hq hcl data hs ha
    exact ⟨size, Discrepancy.all_labels L a W g live means, events⟩
  · have hn := sub_pos.mpr I.grows
    obtain ⟨_,size,means,events⟩ := hP T ((le_max_right _ _).trans hT)
      L I H _ _ a W hdeg hq hcl
      (dominated hn g live) (to_raw L g live data live (fun _ h => h))
      (to_raw L g live data _ (fun _ _ => trivial)) hs hw

    rw [den_count, mul_div_cancel₀ _ hn.ne'] at size
    refine ⟨size, Discrepancy.all_labels L a W g live ?_, ?_⟩
    · intro f hf
      rw [← cell_mean L g live hn]
      exact means f hf
    · intro E he
      rw [← cell_mean L g live hn]
      exact events E he

end Selmer.Marked

#print axioms Selmer.Marked.conditional_prime_law

