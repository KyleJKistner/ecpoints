import Bridge.PowerPairRedraw

/-!
# One bound for every exposed prefix, with no factor for the number of trials

A prefix may be chosen adaptively. Its failure predicate tests a divisor
of the full product, never the remaining right labels. The proof uses
the full product only as a majorant after summing over completions.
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

variable {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℝ → ℕ)

include hp hG in
theorem positive (φ : ↥(MarkedSpace G X)) : 0 < kwConductor (fixedField φ.val) := by
  obtain ⟨m,hm,hk⟩ := Patching.marked_kw p hp hG φ.val
  exact (Nat.sInf_mem (s := {d : ℕ | 0 < d ∧ fixedField φ.val ≤ cyclotomicSubfield d})
      ⟨m,hm,hk⟩).1

def clear (X : ℝ) (P : ℕ) := 0 < P ∧ (P : ℝ) ≤ X^2 ∧ ¬ hit F (T X) P

include hp hG in
theorem all_divisors (φ ψ : ↥(MarkedSpace G X)) (h : ¬hit F (T X) (product φ ψ))
    {P : ℕ} (hd : P ∣ product φ ψ) : clear F T X P := by
  have hp' : 0 < product φ ψ := Nat.mul_pos (positive p hp hG φ) (positive p hp hG ψ)
  refine ⟨Nat.pos_of_dvd_of_pos hd hp',?_,?_⟩
  · refine (Nat.cast_le.mpr (Nat.le_of_dvd hp' hd)).trans ?_
    rw [product,Nat.cast_mul,sq]
    exact mul_le_mul φ.property ψ.property (Nat.cast_nonneg _)
      ((Nat.cast_nonneg _).trans φ.property)
  · rintro ⟨u,hu,ht,hr⟩
    exact h ⟨u,hu,ht,hr.trans hd⟩

variable [Nontrivial G]

include hp hG in
theorem prefixes (ht : Tendsto T atTop atTop) :
    ∃ E : ℝ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ X : ℝ in atTop,
      ∀ [Fintype ↥(MarkedSpace G X)] {I : Type} (tag : ↥(MarkedSpace G X) → I)
        (fail : ↥(MarkedSpace G X) × ↥(MarkedSpace G X) → Prop),
      (∀ a b, tag a = tag b →
        (∀ P : ℕ, P ∣ product a b → clear F T X P) → ¬fail (a,b)) →
      ∑ r ∈ Finset.univ.filter fail, redraw tag r ≤ E X := by
  obtain ⟨E,hE,h⟩ := screened p hp hG F T ht
  refine ⟨E,hE,?_⟩
  filter_upwards [h] with X hx
  intro _ I tag fail pass
  have hb := hx _ (redraw tag) Prod.fst Prod.snd (fun a _ => redraw_nonneg tag a)
    (fun P => (left tag P).le) (fun P => (right tag P).le)
  refine le_trans ?_ hb
  rw [Finset.sum_filter,Finset.sum_filter]
  refine Finset.sum_le_sum fun ⟨a,b⟩ _ => ?_
  by_cases ht' : tag a = tag b
  · by_cases hbad : hit F (T X) (product a b)
    · by_cases hfail : fail (a,b) <;> simp [hbad,hfail,redraw_nonneg]
    · have hn := pass a b ht' (fun _ hs => all_divisors p hp hG F T a b hbad hs)
      simp [hn,hbad]
  · simp [redraw,Ne.symm ht']

end ECPoints.Exclusion.Pair
#print axioms ECPoints.Exclusion.Pair.prefixes
